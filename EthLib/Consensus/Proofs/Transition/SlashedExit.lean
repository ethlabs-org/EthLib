module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.ValidatorStep

import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.PendingConsolidations

/-!
# Slashed validators keep an assigned exit

A slashing assigns an exit epoch, so every slashed validator has one.

Each step keeps it, and a slashed validator stays slashed.

Its withdrawable epoch never decreases.

A slashed validator with an assigned exit keeps its withdrawable epoch.

A newly slashed validator withdraws at least a slashings vector after the slashing.

Take a start where each slashed validator has an activation epoch.

Then a slashed validator also keeps an activation epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Every slashed validator of the state has an assigned exit epoch. -/
def SlashedExitAssigned {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.slashed = true →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- A state with the same registry has the same slashed exits. -/
theorem SlashedExitAssigned.of_validators_eq {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (same : t.validators.data = s.validators.data)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  simpa only [SlashedExitAssigned, same] using held

/-- A step that keeps the caps keeps the slashed exits, when the withdrawal delay is positive. -/
theorem Internal.CapStep.slashed_exit_assigned {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (step : CapStep config s t)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  intro i w after flag
  by_cases inside : i < s.validators.data.size
  · have before := Array.getElem?_eq_getElem inside
    cases oldFlag : s.validators.data[i].slashed with
    | false => exact ((step.withdrawal i _ w before after).2 delay oldFlag flag).1
    | true => exact ((step.withdrawal i _ w before after).1 oldFlag
        (held i _ before oldFlag)).2.1
  · exact step.appended delay i w (by omega) after flag

/-- Proposer and attester slashings keep the exit of every slashed validator assigned. -/
theorem processSlashing_slashed_exit_assigned
    -- The states before and after.
    {f : Fork} {s t : BeaconState preset f}
    -- A proposer slashing or an attester slashing takes `s` to `t`.
    (step : (∃ sl : ProposerSlashing f,
      processProposerSlashing config checks s sl = .ok t) ∨
      (∃ sl : AttesterSlashing preset f,
        processAttesterSlashing config checks s sl = .ok t))
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Every slashed validator of `s` has an assigned exit epoch.
    (held : SlashedExitAssigned s) :
    -- Every slashed validator of `t` has an assigned exit epoch.
    SlashedExitAssigned t := by
  rcases step with ⟨sl, ok⟩ | ⟨sl, ok⟩
  · exact (CapStep.proposerSlashing ok).1.slashed_exit_assigned delay held
  · exact (CapStep.attesterSlashing ok).1.slashed_exit_assigned delay held

/-- Setting one validator keeps the slashed exits, when it keeps the slashed flag.

A validator that was slashed must keep an assigned exit. -/
theorem SlashedExitAssigned.of_setValidator {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v w : Validator}
    (set : s.setValidator i w = .ok t) (flag : w.slashed = v.slashed)
    (kept : v.slashed = true → w.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro j z read slashed
  by_cases eq : j = i.toNat
  · subst j
    have same : z = w := by
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] using read.symm
    subst z
    exact kept (flag ▸ slashed)
  · apply held j z ?_ slashed
    simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, eq, Ne.symm eq] using read

/-- Initiating an exit keeps the exit of every slashed validator assigned. -/
theorem initiateValidatorExit_slashed_exit_assigned {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact held
  · obtain ⟨_, _, shape⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    have data : queued.validators.data = s.validators.data := by rw [shape]
    have read : s.validators.data[i.toNat]? = some v := getValidator_eq_ok_iff.mp found
    -- The exiting validator had no exit, so it was not slashed.
    exact (held.of_validators_eq data).of_setValidator set rfl
      (fun flag => absurd far (held _ v read flag))

/-- A change to execution credentials keeps the exit of every slashed validator assigned. -/
theorem processBlsToExecutionChange_slashed_exit_assigned {f : Fork}
    {s t : BeaconState preset f} {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have set := run.nextOk
  exact held.of_setValidator set rfl
    (fun flag => held _ run.validator (getValidator_eq_ok_iff.mp found) flag)

private theorem switchToCompoundingValidator_slashed_exit_assigned {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} {i : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra i = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  rcases switchToCompoundingValidator_run_or_credentials ok with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr =>
    exact held.of_setValidator rWrite rfl
      (fun flag => held _ rv (getValidator_eq_ok_iff.mp rRead) flag)
  have found := getValidator_eq_ok_iff.mp run.validatorOk
  exact (held.of_setValidator run.switchedOk rfl
    (fun flag => held _ run.validator found flag)).of_validators_eq
      (congrArg (·.data) (queueExcessActiveBalance_validators run.queuedOk))

private theorem queueConsolidation_slashed_exit_assigned {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} {i target : ValidatorIndex}
    {source : Validator}
    (found : getValidator s i = .ok source) (unset : source.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : queueConsolidation config s electra i source target = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  -- The source has no exit, so it is not slashed.
  have clean : source.slashed = false := by
    cases flag : source.slashed with
    | false => rfl
    | true => exact (held _ source (getValidator_eq_ok_iff.mp found) flag unset).elim
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have kept := (held.of_validators_eq rfl).of_setValidator run.writtenOk rfl
    (fun (flag : source.slashed = true) => by simp [clean] at flag)
  exact kept

/-- A consolidation request keeps the exit of every slashed validator assigned. -/
theorem processConsolidationRequest_slashed_exit_assigned {f : Fork}
    {s t : BeaconState preset f} {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t)
    (held : SlashedExitAssigned s) : SlashedExitAssigned t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
      ⟨_, _, _, _, accepted, queued⟩
  · exact held
  · exact switchToCompoundingValidator_slashed_exit_assigned switched held
  · exact queueConsolidation_slashed_exit_assigned (getValidator_eq_ok_iff.mpr accepted.sourceAt)
      accepted.sourceStays queued held

/-- Along a run from genesis, every slashed validator has an assigned exit.

The withdrawal delay must be positive, so a slashing assigns an exit. -/
theorem run_slashed_exit_assigned {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat) (w : Validator) (found : x.state.validators.data[i]? = some w)
    (slashed : w.slashed = true) : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  have kept := DateStep.run run caps
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  have clean := initializeBeaconStateFromEth1_unslashed initialized
  by_cases inside : i < g.state.validators.data.size
  · have before : g.state.validators.data[i]? = some g.state.validators.data[i] :=
      Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
    exact ((kept.withdrawal i _ w before found).2 delay
      (clean _ (Array.mem_of_getElem? before)) slashed).1
  · exact kept.appended delay i w (by omega) found slashed

/-- From genesis, a slashed validator has an assigned activation epoch. -/
theorem Run.slashed_activation_assigned {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (slashed : v.slashed = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH :=
  (run.slashed_activated genesis i v found slashed).2

/-! ## Slashed validators keep an activation epoch -/

/-- Every slashed validator has an assigned exit epoch and an assigned activation epoch. -/
def SlashedActivated {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → v.slashed = true →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH

/-- Each validator with an assigned exit and activation keeps both assigned. -/
private def AssignedKept {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) :
    Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    ∃ w, t.validators.data[i]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      w.activationEpoch ≠ FAR_FUTURE_EPOCH

private theorem AssignedKept.refl {f : Fork} (s : BeaconState preset f) : AssignedKept s s :=
  fun _ v found exit active => ⟨v, found, exit, active⟩

private theorem AssignedKept.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : AssignedKept s t) (two : AssignedKept t u) : AssignedKept s u := by
  intro i v found exit active
  obtain ⟨w, middle, exit', active'⟩ := one i v found exit active
  exact two i w middle exit' active'

private theorem AssignedKept.of_life {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (life : FiniteExitLifecycle s t) : AssignedKept s t := by
  intro i v found exit active
  obtain ⟨w, read, kept⟩ := life.validators i v found exit
  exact ⟨w, read, by rw [kept.exitEpoch exit]; exact exit,
    by rw [kept.activationEpoch active]; exact active⟩

private theorem AssignedKept.of_activated {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (life : ActivatedLifecycle s t) : AssignedKept s t := by
  intro i v found exit active
  obtain ⟨w, read, kept⟩ := life.validators i v found
  exact ⟨w, read, by rw [(kept active).exitEpoch exit]; exact exit,
    by rw [(kept active).activationEpoch active]; exact active⟩

/-- A slot keeps both epochs of each validator with an assigned exit, at every fork. -/
private theorem finiteExit_advanceSlot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) : FiniteExitLifecycle s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : FiniteExitLifecycle s run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact RegistryLifecycle.finiteExit (by exact .of_data rfl)
  have epoched : FiniteExitLifecycle run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact (processEpoch_trace epochedOk).transport (fun a b => FiniteExitLifecycle a b)
        (fun a => .refl a) (fun one two => one.trans two)
        (fun _ _ _ _ edge => (EpochStage.action_cases.mp edge).finiteExitLifecycle)
    · rw [same]
      exact .refl _
  exact cached.trans (epoched.trans (RegistryLifecycle.finiteExit (by exact .of_data rfl)))

/-- A step keeps both epochs of each validator with an assigned exit.

The upgrade keeps an assigned exit whether the validator is registered or not.

That is `upgradeNext_pq_assigned`. -/
private theorem Step.assignedKept {a b : ForkedBeaconState preset}
    (step : Step config checks a b) : AssignedKept a.state b.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (forked := ⟨_, advanced⟩) (property := fun z =>
        AssignedKept a.state z.state)
      (fun {pre post} prior step => by
        by_cases started : .izar ≤ pre.fork
        · -- From Izar the upgrade to PQ carries the registry.
          exact prior.trans (AssignedKept.of_life
            (RegistryLifecycle.of_data (upgradeNext_validators_of_izar_le step started)).finiteExit)
        by_cases late : .izar ≤ post.val.fork
        · intro i v found exit active
          obtain ⟨u, middle, exit', active'⟩ := prior i v found exit active
          obtain ⟨w, read, same, -, assigned⟩ :=
            upgradeNext_pq_assigned step (Nat.lt_of_not_le started) late i u middle exit'
          exact ⟨w, read, assigned, by rw [same]; exact active'⟩
        · exact prior.trans (AssignedKept.of_life
            (registryLifecycle_upgradeNext step (Nat.lt_of_not_le late)).finiteExit))
      (AssignedKept.of_life (finiteExit_advanceSlot slot)) upgrades
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact AssignedKept.of_activated (activatedLifecycle_processBlock blockRun.processedOk)

/-- Each position keeps its slashed flag, where a position past the registry reads unslashed. -/
private def FlagsKept {f : Fork} (s t : BeaconState preset f) : Prop :=
  ∀ i, (slashedFlagAt t i).getD false = (slashedFlagAt s i).getD false

private theorem FlagsKept.of_validators {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data := by rfl) : FlagsKept s t := by
  intro i
  simp only [slashedFlagAt, same]

private theorem FlagsKept.trans {f : Fork} {s t u : BeaconState preset f}
    (one : FlagsKept s t) (two : FlagsKept t u) : FlagsKept s u :=
  fun i => (two i).trans (one i)

private theorem FlagsKept.addValidator {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot
      = .ok t) : FlagsKept s t := by
  have added := addValidatorToRegistry_validators_eq_push ok
  intro i
  simp only [slashedFlagAt, added]
  by_cases before : i < s.validators.data.size
  · simp [Array.getElem?_push, before, Nat.ne_of_lt before]
  · by_cases atEnd : i = s.validators.data.size
    · subst i
      simp [validatorOfDeposit, validatorOfRounded]
    · simp [Array.getElem?_push, before, atEnd]

/-- Every write that keeps the slashed flag of its validator keeps every flag. -/
private theorem flagsLaws {f : Fork} :
    EpochFrameLaws (preset := preset) (fork := f) fun s t => FlagsKept s t where
  refl := fun _ _ => rfl
  trans := fun one two => one.trans two
  setValidatorAt := fun set found _ flag _ _ i => by
    rw [slashedFlagAt_setValidatorAt found set flag]
  increaseBalance := fun ok =>
    FlagsKept.of_validators (congrArg (·.data) (increaseBalance_validators ok))
  decreaseBalance := fun ok =>
    FlagsKept.of_validators (congrArg (·.data) (decreaseBalance_validators ok))
  initiateValidatorExit := fun ok i => by rw [slashedFlagAt_initiateValidatorExit ok]
  addValidatorToRegistry := fun ok _ => FlagsKept.addValidator ok
  eth1DataVotes _ _ := FlagsKept.of_validators
  inactivityScores _ _ := FlagsKept.of_validators
  slashings _ _ := FlagsKept.of_validators
  randaoMixes _ _ := FlagsKept.of_validators
  historicalRoots _ _ := FlagsKept.of_validators
  historicalSummaries _ _ := FlagsKept.of_validators
  participationRecords _ := FlagsKept.of_validators
  pendingDeposits _ _ _ := FlagsKept.of_validators
  pendingConsolidations _ _ := FlagsKept.of_validators
  syncCommittees _ _ _ := FlagsKept.of_validators
  proposerLookahead _ _ := FlagsKept.of_validators
  ptcWindow _ _ := FlagsKept.of_validators
  bookConsolidation _ _ _ _ _ _ _ _ _ := FlagsKept.of_validators
  -- From PQ, the ring writes touch only the attesting sets and the core entry balance.
  coreEntryBalance _ _ := FlagsKept.of_validators
  attestingSets _ _ := FlagsKept.of_validators

private theorem FlagsKept.keep {f : Fork} {s t : BeaconState preset f} (_ : BlockFrame s t)
    (same : t.validators = s.validators) : FlagsKept s t :=
  FlagsKept.of_validators (congrArg (·.data) same)

/-- The steps of a block before its operations keep every slashed flag. -/
private theorem FlagsKept.operationsInput {f : Fork} {s input : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (started : OperationsInput config checks engine s block input) : FlagsKept s input := by
  refine started.step_of FlagsKept (fun _ _ => rfl) (fun one two => one.trans two)
    (fun _ paid => processParentExecutionPayload_step_of FlagsKept (fun _ _ => rfl)
      (fun one two => one.trans two) FlagsKept.keep
      (flagsLaws.processWithdrawalRequest FlagsKept.keep)
      (flagsLaws.processConsolidationRequest FlagsKept.keep) paid)
    (fun headed => ?_)
    (fun _ executed => processBlockExecution_step_of FlagsKept (fun _ _ => rfl)
      (fun one two => one.trans two) FlagsKept.keep
      (flagsLaws.processWithdrawals FlagsKept.keep) executed)
    (fun revealed => ?_) (fun _ voted => ?_)
  · obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
    exact FlagsKept.of_validators
  · obtain ⟨_, rfl⟩ := processRandao_eq revealed
    exact FlagsKept.of_validators
  · obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
    exact FlagsKept.of_validators (by rw [← rest])

/-- A slashing step keeps the lifecycle, and a key it newly slashes has an activation epoch. -/
private def NewlyActivated {f : Fork} (s t : BeaconState preset f) : Prop :=
  RegistryLifecycle s t ∧ ∀ (i : Nat) (w : Validator), t.validators.data[i]? = some w →
    w.slashed = true → (slashedFlagAt s i).getD false = false →
    w.activationEpoch ≠ FAR_FUTURE_EPOCH

private theorem NewlyActivated.refl {f : Fork} (s : BeaconState preset f) : NewlyActivated s s :=
  ⟨.refl s, fun i w found slashed clean => by simp [slashedFlagAt, found, slashed] at clean⟩

private theorem NewlyActivated.trans {f : Fork} {s t u : BeaconState preset f}
    (one : NewlyActivated s t) (two : NewlyActivated t u) : NewlyActivated s u := by
  refine ⟨one.1.trans two.1, fun i w found slashed clean => ?_⟩
  cases middle : t.validators.data[i]? with
  | none => exact two.2 i w found slashed (by simp [slashedFlagAt, middle])
  | some z =>
    cases flag : z.slashed with
    | false => exact two.2 i w found slashed (by simp [slashedFlagAt, middle, flag])
    | true =>
      -- The key was slashed in the first part, and the second keeps its activation.
      have active := one.2 i z middle flag clean
      obtain ⟨later, read, life⟩ := two.1.validators i z middle
      obtain rfl := Option.some.inj (read.symm.trans found)
      rw [life.activationEpoch active]
      exact active

/-- A slashable key is active, so it has an activation epoch. -/
private theorem activated_of_slashable {v : Validator} {epoch : Epoch}
    (slashable : isSlashableValidator v epoch = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  intro far
  have less := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt slashable.1.2 slashable.2)
  rw [far] at less
  have bound := v.withdrawableEpoch.toNat_lt
  change (2 ^ 64 - 1 : Nat) < v.withdrawableEpoch.toNat at less
  omega

private theorem NewlyActivated.slash {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {v : Validator} {whistleblower : Option ValidatorIndex}
    (found : getValidator s index = .ok v)
    (slashable : isSlashableValidator v (getCurrentEpoch s) = true)
    (ok : slashValidator config s index whistleblower = .ok t) : NewlyActivated s t := by
  have life := registryLifecycle_slashValidator ok
  refine ⟨life, fun i w after slashed clean => ?_⟩
  by_cases same : i = index.toNat
  · subst same
    obtain ⟨later, read, kept⟩ := life.validators _ v (getValidator_eq_ok_iff.mp found)
    obtain rfl := Option.some.inj (read.symm.trans after)
    have active := activated_of_slashable slashable
    rw [kept.activationEpoch active]
    exact active
  · -- Another position keeps its flag, so it was slashed before.
    have flags := (slashValidator_slashedFlag ok).2 i same
    have marked : (slashedFlagAt t i).getD false = true := by
      simp [slashedFlagAt, after, slashed]
    rw [flags, clean] at marked
    cases marked

/-- A key that a block newly slashes has an activation epoch after the block. -/
private theorem processBlock_newly_activated {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (ok : processBlock config checks engine s block = .ok t) (i : Nat) (w : Validator)
    (after : t.validators.data[i]? = some w) (slashed : w.slashed = true)
    (clean : (slashedFlagAt s i).getD false = false) :
    w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  have head := FlagsKept.operationsInput started
  -- The operations after the attestations keep the flags and the lifecycle.
  obtain ⟨proposed, slashedState, attested, proposersOk, attestersOk, attestationsOk, rest⟩ :=
    processOperations_folds_of (fun a b => FlagsKept a b ∧ RegistryLifecycle a b)
      (fun _ => ⟨fun _ => rfl, .refl _⟩)
      (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
      (fun deposited => ⟨flagsLaws.processDeposit FlagsKept.keep deposited,
        registryLifecycle_processDeposit deposited⟩)
      (fun exited => ⟨flagsLaws.processVoluntaryExit exited,
        registryLifecycle_processVoluntaryExit exited⟩)
      (fun changed => ⟨flagsLaws.processBlsToExecutionChange changed,
        registryLifecycle_processBlsToExecutionChange changed⟩)
      (fun requested => ⟨flagsLaws.processExecutionRequests FlagsKept.keep requested,
        registryLifecycle_processExecutionRequests requested⟩)
      operated
  -- The sync aggregate and the attestations keep the registry.
  have tail : t.validators.data = last.validators.data := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      rfl
    · cases synced
      rfl
  have attestedSame : attested.validators.data = slashedState.validators.data :=
    foldlM_ok_rel (fun a b => b.validators.data = a.validators.data) (fun _ => rfl)
      (fun one two => by rw [two, one])
      (fun _ _ _ ok => congrArg (·.data) (processAttestation_registry ok).1) attestationsOk
  -- The slashings activate each key they newly slash.
  have proposedNew : NewlyActivated input proposed :=
    foldlM_ok_rel NewlyActivated NewlyActivated.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        obtain ⟨run, -⟩ := processProposerSlashing_steps ok
        exact NewlyActivated.slash run.proposerOk run.slashable
          (slashValidator_of_processProposerSlashing ok)) proposersOk
  have slashingsNew : NewlyActivated proposed slashedState :=
    foldlM_ok_rel NewlyActivated NewlyActivated.refl (fun one two => one.trans two)
      (fun _ _ _ ok => foldlM_slashIfSlashable_rel NewlyActivated NewlyActivated.refl
        (fun one two => one.trans two)
        (fun found slashable slashed => NewlyActivated.slash found slashable slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) attestersOk
  -- The key is slashed after the slashings, and it was not before them.
  have marked : (slashedFlagAt slashedState i).getD false = true := by
    have late : (slashedFlagAt t i).getD false = true := by
      simp [slashedFlagAt, after, slashed]
    have kept := rest.1 i
    simp only [slashedFlagAt, tail, attestedSame] at late kept ⊢
    rw [← kept]
    exact late
  cases read : slashedState.validators.data[i]? with
  | none => simp [slashedFlagAt, read] at marked
  | some z =>
    have flag : z.slashed = true := by simpa [slashedFlagAt, read] using marked
    have active := (proposedNew.trans slashingsNew).2 i z read flag (by rw [head i]; exact clean)
    -- The steps after the slashings keep its activation.
    have life := (RegistryLifecycle.of_data attestedSame).trans
      (rest.2.trans (RegistryLifecycle.of_data tail))
    obtain ⟨later, found, kept⟩ := life.validators i z read
    obtain rfl := Option.some.inj (found.symm.trans after)
    rw [kept.activationEpoch active]
    exact active

/-- A key that a step newly slashes has an activation epoch after the step. -/
private theorem Step.newly_activated {a b : ForkedBeaconState preset}
    (step : Step config checks a b) (i : Nat) (w : Validator)
    (after : b.state.validators.data[i]? = some w) (slashed : w.slashed = true)
    (clean : (slashedFlagAt a.state i).getD false = false) :
    w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  cases step with
  -- A slot step sets no flag.
  | slot ok =>
    have same := slashedFlagAt_advanceSlotAcross ok i
    rw [clean] at same
    simp [slashedFlagAt, after, slashed] at same
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_newly_activated blockRun.processedOk i w after slashed clean

/-- A step keeps every slashed validator with an assigned exit and activation.

The withdrawal delay must be positive. -/
private theorem Step.slashedActivated {a b : ForkedBeaconState preset}
    (step : Step config checks a b) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (held : SlashedActivated a.state) : SlashedActivated b.state := by
  have capped := DateStep.run (Run.nil.snoc step) caps
  intro i w after slashed
  cases flag : (slashedFlagAt a.state i).getD false with
  | false =>
    -- A newly slashed key gets an exit from the slashing.
    refine ⟨?_, step.newly_activated i w after slashed flag⟩
    by_cases inside : i < a.state.validators.data.size
    · have before := Array.getElem?_eq_getElem inside
      have unslashed : a.state.validators.data[i].slashed = false := by
        simpa [slashedFlagAt, before] using flag
      exact ((capped.withdrawal i _ w before after).2 delay unslashed slashed).1
    · exact capped.appended delay i w (by omega) after slashed
  | true =>
    cases found : a.state.validators.data[i]? with
    | none => simp [slashedFlagAt, found] at flag
    | some v =>
      have marked : v.slashed = true := by simpa [slashedFlagAt, found] using flag
      obtain ⟨exit, active⟩ := held i v found marked
      obtain ⟨w', read, exit', active'⟩ := step.assignedKept i v found exit active
      obtain rfl := Option.some.inj (read.symm.trans after)
      exact ⟨exit', active'⟩

/-- A run keeps every slashed validator with an assigned exit and activation.

The start must have both for each slashed validator. -/
theorem Run.slashedActivated_of {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (start : SlashedActivated x.state) : SlashedActivated y.state := by
  induction run with
  | nil => exact start
  | snoc pre step ih => exact step.slashedActivated caps delay ih

/-- Along a run from genesis, every slashed validator has an assigned exit and activation epoch.

The withdrawal delay must be positive, so a slashing assigns an exit. -/
theorem Run.slashedActivated {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    SlashedActivated x.state := by
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  have clean := initializeBeaconStateFromEth1_unslashed initialized
  refine run.slashedActivated_of caps delay (fun i v found slashed => ?_)
  rw [clean v (Array.mem_of_getElem? found)] at slashed
  cases slashed

/-- A newly slashed validator that had exited at the start was not yet withdrawable there. -/
theorem Run.newly_slashed_initial_exited_unwithdrawable {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- From Izar an unseated entrant exits at the current epoch, with this delay.
    (delay : .izar ≤ y.fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The position `i` holds `w` in `y`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `v` is not slashed.
    (unslashed : v.slashed = false)
    -- The validator `w` is slashed.
    (slashed : w.slashed = true)
    -- The exit epoch of `v` is at or before the current epoch of `x`.
    (exited : v.exitEpoch ≤ getCurrentEpoch x.state) :
    -- The withdrawable epoch of `v` is after the current epoch of `x`.
    getCurrentEpoch x.state < v.withdrawableEpoch := by
  apply UInt64.not_le.mp
  intro withdrawn
  -- The flag alone survives the upgrade to PQ, so no registration premise is needed.
  have flag := (CapStep.run_retired_unslashed run caps delay
    i v w before after exited unslashed withdrawn).1
  simp [slashed] at flag

/-- New slashings delay withdrawal by the slashings-vector length from the run's start epoch. -/
theorem Run.newly_slashed_withdrawableEpoch_of_caps {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The position `i` holds `w` in `y`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `v` is not slashed.
    (unslashed : v.slashed = false)
    -- The validator `w` is slashed.
    (slashed : w.slashed = true) :
    -- The exit epoch of `w` is assigned.
    w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- Its withdrawable epoch is the slashings vector length or more after the start epoch.
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        w.withdrawableEpoch.toNat :=
  ((DateStep.run run caps).withdrawal i v w before after).2
    delay unslashed slashed

-- The name `start` stays for callers that pass it by name.
set_option linter.unusedVariables false in
/-- `Run.newly_slashed_withdrawableEpoch_of_caps`, kept for compatibility.

Since pq-orbit dcf80de99 it reads nothing of `start`; task 393 keeps its callers unchanged. -/
theorem Run.newly_slashed_withdrawableEpoch {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (start : SlashedActivated x.state)
    (i : Nat) (v w : Validator)
    (before : x.state.validators.data[i]? = some v)
    (after : y.state.validators.data[i]? = some w)
    (unslashed : v.slashed = false) (slashed : w.slashed = true) :
    w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
        w.withdrawableEpoch.toNat :=
  run.newly_slashed_withdrawableEpoch_of_caps caps delay i v w before after
    unslashed slashed

/-- Before the slashings stage, a slashed validator with an assigned exit keeps that exit. -/
theorem EpochTrace.slashed_withdrawableEpoch_mono
    -- The states before and after.
    {fork : Fork} {s t : BeaconState preset fork}
    -- The stages of justification, inactivity, rewards and the registry take `s` to `t`.
    (trace : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry] s t)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `s`.
    (before : s.validators.data[i]? = some v)
    -- The position `i` holds `w` in `t`.
    (after : t.validators.data[i]? = some w)
    -- The validator `v` is slashed.
    (slashed : v.slashed = true)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator `w` is slashed.
    w.slashed = true ∧
      -- It keeps the exit epoch.
      w.exitEpoch = v.exitEpoch ∧
      -- Its withdrawable epoch does not decrease.
      v.withdrawableEpoch ≤ w.withdrawableEpoch := by
  cases trace with | cons justified rest =>
    cases rest with | cons inactivity rest =>
      cases rest with | cons rewarded rest =>
        cases rest with | cons registered rest =>
          cases rest
          have one := (EpochStage.action_cases.mp justified).validators_eq
            ⟨nofun, nofun, nofun, fun _ => nofun⟩
          have two := (EpochStage.action_cases.mp inactivity).validators_eq
            ⟨nofun, nofun, nofun, fun _ => nofun⟩
          have three := (EpochStage.action_cases.mp rewarded).validators_eq
            ⟨nofun, nofun, nofun, fun _ => nofun⟩
          have atRegistry := before
          rw [← one, ← two, ← three] at atRegistry
          have ok := EpochStage.action_cases.mp registered
          have kept := ((CapStep.registry ok).1.withdrawal i v w atRegistry after).1
            slashed assigned
          -- At every fork the registry updates keep an assigned exit and its withdrawable epoch.
          obtain ⟨last, located, life⟩ :=
            (EpochStage.Edge.finiteExitLifecycle (k := .registry) ok).validators i v atRegistry
              assigned
          obtain rfl : last = w := Option.some.inj (located.symm.trans after)
          exact ⟨kept.1, life.exitEpoch assigned,
            (withdrawableKept_processRegistryUpdates ok i v _ atRegistry after assigned).1⟩

/-- A slashed validator with an assigned exit stays slashed, with an assigned exit. -/
theorem Run.slashed_withdrawableEpoch_mono_epoch_of_assigned
    -- The first and last states of the run, and two states of the fork of `outer`.
    {x outer : ForkedBeaconState preset} {s t : BeaconState preset outer.fork}
    -- Some stages of an epoch.
    {stages : List EpochStage}
    -- A run from `x` to `outer`.
    (run : Run config checks x outer)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The cache step of the next slot takes `outer` to `s`.
    (cached : processSlot outer.state = .ok s)
    -- The stages take `s` to `t`.
    (trace : EpochTrace (EpochStage.action config checks) stages s t)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The position `i` holds `w` in `t`.
    (after : t.validators.data[i]? = some w)
    -- The validator `v` is slashed.
    (slashed : v.slashed = true)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator `w` is slashed.
    w.slashed = true ∧
      -- Its exit epoch is assigned.
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- Its withdrawable epoch does not decrease.
      v.withdrawableEpoch ≤ w.withdrawableEpoch := by
  -- The cache step keeps the registry, the slot and the proposer lookahead.
  have cacheStep : CapStep config outer.state s := by
    obtain ⟨_, rfl⟩ := processSlot_ok cached
    exact CapStep.data
  have span :=
    ((DateStep.run run caps).trans cacheStep.toDate).trans
      (CapStep.epochTrace trace).toDate
  obtain ⟨flag, exit, same⟩ := (span.withdrawal i v w before after).1 slashed assigned
  exact ⟨flag, exit, by rw [same]; exact UInt64.le_refl _⟩

/-- `Run.slashed_withdrawableEpoch_mono_epoch_of_assigned`, with the exit from `start`.

Kept for compatibility. -/
theorem Run.slashed_withdrawableEpoch_mono_epoch
    {x outer : ForkedBeaconState preset} {s t : BeaconState preset outer.fork}
    {stages : List EpochStage}
    (run : Run config checks x outer)
    (caps : CapOrder preset)
    (start : SlashedActivated x.state)
    (cached : processSlot outer.state = .ok s)
    (trace : EpochTrace (EpochStage.action config checks) stages s t)
    (i : Nat) (v w : Validator)
    (before : x.state.validators.data[i]? = some v) (after : t.validators.data[i]? = some w)
    (slashed : v.slashed = true) :
    w.slashed = true ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      v.withdrawableEpoch ≤ w.withdrawableEpoch :=
  run.slashed_withdrawableEpoch_mono_epoch_of_assigned caps cached trace i v w
    before after slashed (start i v before slashed).1

/-- A slashed validator with an assigned exit keeps its withdrawable epoch along a run. -/
theorem Run.slashed_withdrawable_eq_of_assigned {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The position is `i`, and `v` and `w` are validator records.
    (i : Nat) (v w : Validator)
    -- The position `i` holds `v` in `x`.
    (before : x.state.validators.data[i]? = some v)
    -- The position `i` holds `w` in `y`.
    (after : y.state.validators.data[i]? = some w)
    -- The validator `v` is slashed.
    (slashed : v.slashed = true)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The validator `w` is slashed.
    w.slashed = true ∧
      -- It keeps the withdrawable epoch.
      w.withdrawableEpoch = v.withdrawableEpoch := by
  -- A slashing sets the withdrawable epoch once, so a validator already slashed keeps it.
  obtain ⟨flag, -, same⟩ :=
    ((DateStep.run run caps).withdrawal i v w
      before after).1 slashed assigned
  exact ⟨flag, same⟩

/-- `Run.slashed_withdrawable_eq_of_assigned`, with the exit from `start`.

Kept for compatibility. -/
theorem Run.slashed_withdrawable_eq {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (start : SlashedActivated x.state)
    (i : Nat) (v w : Validator)
    (before : x.state.validators.data[i]? = some v)
    (after : y.state.validators.data[i]? = some w)
    (slashed : v.slashed = true) :
    w.slashed = true ∧ w.withdrawableEpoch = v.withdrawableEpoch :=
  run.slashed_withdrawable_eq_of_assigned caps i v w before after slashed
    (start i v before slashed).1

/-- From Altair, a validator that a step newly slashes was activated by the epoch of its start. -/
theorem Step.slashed_activated {a b : ForkedBeaconState preset}
    -- A step from `a` to `b`.
    (step : Step config checks a b)
    -- The fork of `a` is Altair or later.
    (altair : .altair ≤ a.fork)
    -- The fork of `b` is before Gloas.
    (early : b.fork < .glamsterdam)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The current epoch of `a` is below the far future epoch, and a position `i`.
    (finite : getCurrentEpoch a.state < FAR_FUTURE_EPOCH) (i : Nat)
    -- A validator at the position that has begun to exit at the start is activated there.
    (exited : ∀ v, a.state.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.activationEpoch ≤ getCurrentEpoch a.state)
    -- The position is slashed in `b`, and unslashed or absent from the registry in `a`.
    (flip : (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
      (b.state.validators.data[i]?.map (·.slashed)).getD false) = true) :
    -- The position holds a validator `v` in `a`.
    ∃ v, a.state.validators.data[i]? = some v ∧
      -- Its activation epoch is assigned.
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- Its activation epoch is at most the current epoch of `a`.
      v.activationEpoch.toNat ≤ (getCurrentEpoch a.state).toNat := by
  have capped :=
    DateStep.run (Run.nil.snoc step) caps
  have chain := step.chainStep
  -- A step can assign an exit only to a key already activated by its starting epoch.
  have assignedActivated : ∀ {v w : Validator}, a.state.validators.data[i]? = some v →
      b.state.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch a.state :=
    fun found later unset set =>
      -- The other way to assign an exit needs a step that reaches Izar.
      (chain.exit_assigned_activated altair found later unset set).resolve_right
        fun ⟨izar, _⟩ => absurd (Nat.lt_of_le_of_lt izar early) (by decide)
  clear altair
  obtain ⟨before, after⟩ : (a.state.validators.data[i]?.map (·.slashed)).getD false = false ∧
      (b.state.validators.data[i]?.map (·.slashed)).getD false = true := by
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using flip
  obtain ⟨w, later, slashed⟩ : ∃ w, b.state.validators.data[i]? = some w ∧ w.slashed = true := by
    cases found : b.state.validators.data[i]? with
    | none => simp [found] at after
    | some w => exact ⟨w, rfl, by simpa [found] using after⟩
  cases step with
  -- A slot step sets no flag.
  | slot ok =>
    have := slashedFlagAt_advanceSlotAcross ok i
    simp only [slashedFlagAt, before, after] at this
    cases this
  | @block fork s t engine signed due ok =>
    cases found : s.validators.data[i]? with
    -- A block appends its new keys unassigned, so it does not append a slashed key.
    | none =>
      have outside := Array.getElem?_eq_none_iff.mp found
      have assigned := capped.appended delay i w outside later slashed
      -- The state after the block keeps its name, so the substitution below can replace it.
      obtain ⟨blockRun, done⟩ := applySignedBlock_steps ok
      have blockOk : processBlock config checks engine s signed.message = .ok t :=
        done ▸ blockRun.processedOk
      obtain ⟨run, processed⟩ := processBlock_ok blockOk
      have same : run.operated.validators.data = t.validators.data := by
        rw [processed]
        exact run.syncedStep_of (fun a b => a.validators.data = b.validators.data) (fun _ => rfl)
          fun _ synced => by
            obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
            rfl
      have size :=
        congrArg (·.data.size) (OperationsInput.validators_eq early (.of_run run.input))
      exact absurd (processOperations_new_validator_epochs_unassigned run.operatedOk i w
        (by simp only at size outside ⊢; omega) (by rw [same]; exact later)).2 assigned
    | some v =>
      have unslashed : v.slashed = false := by simpa [found] using before
      have set := ((capped.withdrawal i v w found later).2 delay unslashed slashed).1
      have reached : v.activationEpoch ≤ getCurrentEpoch s := by
        by_cases unset : v.exitEpoch = FAR_FUTURE_EPOCH
        -- The step assigns the exit, so the key is activated at its start.
        · exact assignedActivated found later unset set
        -- A key that has begun to exit at the start is activated there, by the hypothesis.
        · exact exited v found unset
      have bound : (getCurrentEpoch s).toNat < FAR_FUTURE_EPOCH.toNat :=
        UInt64.lt_iff_toNat_lt.mp finite
      refine ⟨v, rfl, fun far => ?_, UInt64.le_iff_toNat_le.mp reached⟩
      have := UInt64.le_iff_toNat_le.mp reached
      rw [far] at this
      change 18446744073709551615 ≤ _ at this
      change _ < 18446744073709551615 at bound
      omega

end EthLib.Consensus
