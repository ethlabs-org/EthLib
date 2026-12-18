module

public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import Std.Data.TreeSet.Lemmas

/-!
# Pending consolidation sources and lifecycle

Every pending source remains in the validator registry along a run.

Electra starts an empty queue, requests append existing indices, and processing drops a prefix.

With positive withdrawal delay, sources are distinct and keep their activation and exit ordering.

An assigned exit prevents a source from being queued twice, and slashing only delays withdrawal.

The queue is in the order of its sources' exits, so no pending source can withdraw yet.
-/

@[expose] public section
namespace EthLib.Consensus
open Base
variable {preset : Preset} {config : Config} {checks : SignatureChecks}

def SamePendingQueue {f : Fork} (s t : BeaconState preset f) : Prop :=
  t.pendingConsolidations = s.pendingConsolidations

/-- A step keeps the pending consolidations and the earliest consolidation epoch.

Only a consolidation request, the pass of an epoch and the Electra upgrade write either. -/
private def QueueKept {f : Fork} (s t : BeaconState preset f) : Prop :=
  (t.pendingConsolidations, t.earliestConsolidationEpoch) =
    (s.pendingConsolidations, s.earliestConsolidationEpoch)

private theorem QueueKept.queue {f : Fork} {s t : BeaconState preset f} (kept : QueueKept s t) :
    SamePendingQueue s t :=
  congrArg Prod.fst kept

private theorem QueueKept.earliest {f : Fork} {s t : BeaconState preset f}
    (kept : QueueKept s t) : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch :=
  congrArg Prod.snd kept

private theorem QueueKept.trans {f : Fork} {s t u : BeaconState preset f}
    (one : QueueKept s t) (two : QueueKept t u) : QueueKept s u :=
  Eq.trans two one

private theorem QueueKept.fold {f : Fork} {s t : BeaconState preset f} {α ε : Type}
    {step : BeaconState preset f → α → Except ε (BeaconState preset f)} {xs : List α}
    (kept : ∀ a item b, step a item = .ok b → QueueKept a b)
    (ok : xs.foldlM step s = .ok t) : QueueKept s t :=
  foldlM_ok_invariant (QueueKept s)
    (fun _ _ _ prior computed => prior.trans (kept _ _ _ computed)) rfl ok

private theorem QueueKept.setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {i : Nat} {v : Validator} (ok : s.setValidatorAt i v = .ok t) : QueueKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  rfl

private theorem QueueKept.setValidator {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {v : Validator} (ok : s.setValidator i v = .ok t) :
    QueueKept s t :=
  setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem QueueKept.increase {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {amount : Gwei} (ok : increaseBalance s i amount = .ok t) :
    QueueKept s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem QueueKept.decrease {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} {amount : Gwei} (ok : decreaseBalance s i amount = .ok t) :
    QueueKept s t := by
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  rfl

private theorem QueueKept.addValidator {f : Fork} {s t : BeaconState preset f}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot
      = .ok t) : QueueKept s t := by
  unfold addValidatorToRegistry at ok
  split at ok
  · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
    rfl
  · split at ok <;> cases ok
    rfl

/-- Starting an exit writes one validator and the exit queue only. -/
private theorem initiateValidatorExit_kept {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) :
    t.balances = s.balances ∧ QueueKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨rfl, rfl⟩

/-- Starting an exit writes one validator and the exit queue only.

So it keeps the balances and the pending consolidations. -/
theorem initiateValidatorExit_balances_eq_and_pendingConsolidations_eq {f : Fork}
    {s t : BeaconState preset f} {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) :
    t.balances = s.balances ∧ t.pendingConsolidations = s.pendingConsolidations :=
  ⟨(initiateValidatorExit_kept ok).1, (initiateValidatorExit_kept ok).2.queue⟩

private theorem QueueKept.exit {f : Fork} {s t : BeaconState preset f}
    {i : ValidatorIndex} (ok : initiateValidatorExit config s i = .ok t) : QueueKept s t :=
  (initiateValidatorExit_kept ok).2

private theorem QueueKept.rewards {f : Fork} {s t : BeaconState preset f}
    (ok : processRewardsAndPenalties config s = .ok t) : QueueKept s t := by
  unfold QueueKept
  rw [processRewardsAndPenalties_frame ok]

private theorem QueueKept.slashings {f : Fork} {s t : BeaconState preset f}
    (ok : processSlashings s = .ok t) : QueueKept s t := by
  unfold QueueKept
  rw [processSlashings_frame ok]

private theorem QueueKept.compounding {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) : QueueKept s t := by
  rcases switchToCompoundingValidator_run_or_credentials ok with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr => exact setValidator rWrite
  apply (setValidator run.switchedOk).trans
  obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  rw [SwitchToCompoundingValidatorRun.result, queued]
  rfl

theorem SamePendingQueue.compounding {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) : SamePendingQueue s t :=
  (QueueKept.compounding ok).queue

/-- A step keeps the pending consolidations and does not lower the earliest consolidation epoch.

At PQ an admission and the refill book consolidation churn, which raises that epoch. -/
private def QueueAdvanced {f : Fork} (s t : BeaconState preset f) : Prop :=
  SamePendingQueue s t ∧
    ∀ electra, s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra

private theorem QueueAdvanced.refl {f : Fork} (s : BeaconState preset f) : QueueAdvanced s s :=
  ⟨rfl, fun _ => UInt64.le_refl _⟩

private theorem QueueAdvanced.trans {f : Fork} {s t u : BeaconState preset f}
    (one : QueueAdvanced s t) (two : QueueAdvanced t u) : QueueAdvanced s u :=
  ⟨two.1.trans one.1, fun electra => UInt64.le_trans (one.2 electra) (two.2 electra)⟩

private theorem QueueKept.advanced {f : Fork} {s t : BeaconState preset f}
    (kept : QueueKept s t) : QueueAdvanced s t :=
  ⟨kept.queue, fun electra => UInt64.le_of_eq (congrFun kept.earliest electra).symm⟩

/-- A step keeps the pending consolidations and the slashed flag of each old validator.

Each old validator also keeps its index and its withdrawable epoch.

The pending deposits and the PQ refill are such steps.

They credit balances, append validators and write activations. -/
private def DepositKept {f : Fork} (s t : BeaconState preset f) : Prop :=
  SamePendingQueue s t ∧ s.validators.data.size ≤ t.validators.data.size ∧
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w : Validator, t.validators.data[i]? = some w ∧
        w.withdrawableEpoch = v.withdrawableEpoch ∧ w.slashed = v.slashed

namespace DepositKept

variable {f : Fork}

private theorem of_eq {s t : BeaconState preset f} (validators : t.validators = s.validators)
    (queue : SamePendingQueue s t) : DepositKept s t :=
  ⟨queue, Nat.le_of_eq (by rw [validators]),
    fun _ v found => ⟨v, by rw [validators]; exact found, rfl, rfl⟩⟩

private theorem refl (s : BeaconState preset f) : DepositKept s s := of_eq rfl rfl

private theorem trans {s m t : BeaconState preset f} (one : DepositKept s m)
    (two : DepositKept m t) : DepositKept s t := by
  refine ⟨two.1.trans one.1, Nat.le_trans one.2.1 two.2.1, fun i v found => ?_⟩
  obtain ⟨w, read, withdrawable, flag⟩ := one.2.2 i v found
  obtain ⟨u, read', withdrawable', flag'⟩ := two.2.2 i w read
  exact ⟨u, read', withdrawable'.trans withdrawable, flag'.trans flag⟩

/-- A write that keeps the withdrawable epoch and the slashed flag at its position. -/
private theorem put {s : BeaconState preset f} {i : Nat} {inside : i < s.validators.data.size}
    {v : Validator} (same : ∀ old, s.validators.data[i]? = some old →
      v.withdrawableEpoch = old.withdrawableEpoch ∧ v.slashed = old.slashed) :
    DepositKept s (s.putValidator i inside v) := by
  refine ⟨rfl, by simp [BeaconState.putValidator], fun j w read => ?_⟩
  by_cases hit : i = j
  · subst j
    exact ⟨v, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside],
      same w read⟩
  · exact ⟨w, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, hit, Ne.symm hit] using read, rfl, rfl⟩

private theorem setValidatorAt {s t : BeaconState preset f} {i : Nat} {old v : Validator}
    (read : s.validators.data[i]? = some old) (set : s.setValidatorAt i v = .ok t)
    (withdrawable : v.withdrawableEpoch = old.withdrawableEpoch) (flag : v.slashed = old.slashed) :
    DepositKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact put fun w atIndex => by
    obtain rfl := Option.some.inj (read.symm.trans atIndex)
    exact ⟨withdrawable, flag⟩

private theorem setValidator {s t : BeaconState preset f} {i : ValidatorIndex} {old v : Validator}
    (found : getValidator s i = .ok old) (set : s.setValidator i v = .ok t)
    (withdrawable : v.withdrawableEpoch = old.withdrawableEpoch) (flag : v.slashed = old.slashed) :
    DepositKept s t :=
  setValidatorAt (getValidator_eq_ok_iff.mp found) (by rwa [← setValidator_eq_setValidatorAt])
    withdrawable flag

private theorem increase {s t : BeaconState preset f} {i : ValidatorIndex} {amount : Gwei}
    (ok : increaseBalance s i amount = .ok t) : DepositKept s t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  exact of_eq rfl rfl

private theorem append {s t : BeaconState preset f} {v : Validator}
    (added : t.validators.data = s.validators.data.push v) (queue : SamePendingQueue s t) :
    DepositKept s t := by
  refine ⟨queue, by rw [added, Array.size_push]; omega, fun i old found => ⟨old, ?_, rfl, rfl⟩⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

private theorem deposit {d : PendingDeposit} {s t : BeaconState preset f}
    (ok : applyPendingDeposit config checks s d = .ok t) : DepositKept s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact refl _
  · exact increase raised
  · exact append (addValidatorToRegistry_validators_eq_push added)
      (QueueKept.addValidator added).queue
  -- From PQ the new validator of a legacy deposit exits at once, which writes only that validator.
  · obtain ⟨pushed, -⟩ := exitAtOnce_spec added position read written
    obtain ⟨_, rfl⟩ := setValidator_ok written
    exact append pushed (QueueKept.addValidator added).queue

/-- The pending deposits keep the queue and the withdrawals of the old validators, at every fork. -/
private theorem atFork {electra : .pectra ≤ f} {s t : BeaconState preset f}
    (ok : processPendingDepositsAtFork config checks s electra = .ok t) : DepositKept s t := by
  unfold processPendingDepositsAtFork at ok
  exact processPendingDeposits_of DepositKept refl (fun one two => one.trans two)
    (fun step => deposit step) (fun _ _ _ => of_eq rfl rfl) ok

end DepositKept

/-- An epoch stage keeps the pending consolidations, unless it is the stage that processes them. -/
theorem EpochStage.Edge.samePendingQueue {f : Fork} {stage : EpochStage}
    {s t : BeaconState preset f} (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .pendingConsolidations) : SamePendingQueue s t := by
  cases stage
  case rewards => exact (QueueKept.rewards edge).queue
  case slashings => exact (QueueKept.slashings edge).queue
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact (DepositKept.atFork edge).1
    · exact edge ▸ rfl
  case pendingConsolidations => exact absurd rfl other
  case registry => exact (processRegistryUpdates_kept edge).2
  case effectiveBalances =>
    show t.pendingConsolidations = s.pendingConsolidations
    rw [processEffectiveBalanceUpdates_frame edge]
  all_goals exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.1

variable {fork : Fork} {state after : BeaconState preset fork}
  {engine : ExecutionEngine preset fork}

namespace QueueKept

private theorem slash {i : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state i whistleblower = .ok after) :
    QueueKept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have first := (exit run.exitedOk).trans (setValidator run.markedOk)
  have second : QueueKept run.marked run.last :=
    (show QueueKept run.marked { run.marked with slashings := run.slashings } from rfl).trans
      ((decrease run.loweredOk).trans ((increase run.raisedOk).trans (increase run.lastOk)))
  apply (first.trans second).trans
  rw [run.result_writes]
  rfl

private theorem proposer {slashing : ProposerSlashing fork}
    (ok : processProposerSlashing config checks state slashing = .ok after) :
    QueueKept state after := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact slash slashed

private theorem slashIf {step next : BeaconState preset fork × Bool} {index : ValidatorIndex}
    (ok : slashIfSlashable config step index = .ok next) : QueueKept step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact run.result_of slashedAny rfl fun _ _ slashed => slash slashed

private theorem attester {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks state slashing = .ok after) :
    QueueKept state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_ok_invariant (fun step : BeaconState preset fork × Bool =>
    QueueKept state step.1)
    (fun _ _ _ prior ok => prior.trans (slashIf ok))
    (show QueueKept state (state, false).1 from rfl) folded

private theorem voluntary {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks state signed = .ok after) :
    QueueKept state after :=
  exit (processVoluntaryExit_initiates ok)

private theorem bls {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after) :
    QueueKept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have set := run.nextOk
  exact setValidator set

private theorem deposit {before : fork < .hegota} {deposit : Deposit}
    (electra : .pectra ≤ fork)
    (ok : processDeposit config checks before state deposit = .ok after) :
    QueueKept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, _⟩
  · rfl
  · rfl
  · exact (addValidator added :)
  · exact absurd electra (Nat.not_le_of_lt early)

private theorem depositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest state electra request = .ok after) :
    QueueKept state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
  rfl

/-- A partial withdrawal writes the exit churn and the pending partial withdrawals only. -/
private theorem partialWithdrawal {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config state electra index v amount owed = .ok after) :
    QueueKept state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at ok
  obtain ⟨_, _, _, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at ok
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := ok
    -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    rfl
  · cases ok
    rfl

private theorem withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    QueueKept state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact exit exited
  · exact partialWithdrawal withdrawn

/-- From Izar, an exit request of the parent payload keeps the state or starts an exit. -/
private theorem voluntaryRequest {pq : .izar ≤ fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config state pq request = .ok after) :
    QueueKept state after := by
  rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
  · rfl
  · exact exit exited

private theorem attestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (electra : .pectra ≤ fork)
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    QueueKept state after := by
  rw [processAttestation_of_altair (show .altair ≤ fork from Nat.le_trans (by decide) electra)]
    at ok
  obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes ok
  have last : QueueKept raised after := by
    rw [written]
    rfl
  have flagged : ∀ (current : Bool) (participation : EpochParticipation preset fork),
      QueueKept state (setEpochParticipation state current participation) := by
    intro current participation
    unfold setEpochParticipation
    split <;> rfl
  exact (flagged _ _).trans ((increase raisedOk).trans last)

private theorem withdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : processWithdrawals state capella payload = .ok after) :
    QueueKept state after :=
  processWithdrawals_of QueueKept rfl (fun _ applied => by
    apply applyExpectedWithdrawals_of_setters QueueKept (fun _ => rfl)
      (fun one two => one.trans two) (fun ok => by rw [applyWithdrawal_eq ok]; rfl)
      _ _ _ _ _ _ applied
    all_goals exact fun _ _ => rfl) ok

private theorem blockExecution {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine state body bellatrix = .ok after) :
    QueueKept state after :=
  processBlockExecution_of_writes QueueKept rfl (fun one two => one.trans two) withdrawals
    (fun _ _ => rfl) ok

/-- From Gloas, the payload of the parent is a step of a relation that each request is.

Its other parts are block frames that keep the queue and the validators.

So the relation must hold across those, and across the withdrawal and consolidation requests.

From PQ it must also hold across the exit requests that the payload carries. -/
private theorem parentPayload_of (step : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, step s s)
    (trans : ∀ {a b c}, step a b → step b c → step a c)
    (keep : ∀ {a b : BeaconState preset fork}, QueueKept a b → BlockFrame a b →
      b.validators = a.validators → step a b)
    (withdrawal : ∀ {a b} {electra : .pectra ≤ fork} {request : WithdrawalRequest},
      processWithdrawalRequest config a electra request = .ok b → step a b)
    (consolidation : ∀ {a b} {electra : .pectra ≤ fork} {request : ConsolidationRequest},
      processConsolidationRequest config a electra request = .ok b → step a b)
    (voluntary : ∀ {a b} {pq : .izar ≤ fork} {request : VoluntaryExitRequest},
      processVoluntaryExitRequest config a pq request = .ok b → step a b)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks state gloas body = .ok after) :
    step state after := by
  rcases processParentExecutionPayload_cases ok with rfl | applied
  · exact refl _
  obtain ⟨_, requested, _, settledOk, ran, _, rfl⟩ := applyParentExecutionPayload_writes applied
  refine trans (b := requested) ?_ (keep rfl (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl)
  simp only [processParentRequests, bind_ok_iff, ← Array.foldlM_toList] at ran
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, _, exitsOk, last⟩ :=
    ran
  have settled := settleParentPayment_eq settledOk
  refine trans (keep (by rw [settled]; rfl) (frame_settleParentPayment settledOk)
      (by rw [settled])) <|
    trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => keep (depositRequest ok)
      (frame_processDepositRequest ok) (processDepositRequest_registry_balances ok).1)
      depositsOk) <|
    trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => withdrawal ok) withdrawalsOk) <|
    trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => consolidation ok) consolidationsOk) <|
    trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => by
      have frame := frame_processBuilderDepositRequest ok
      obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders ok
      exact keep rfl frame rfl) buildersOk) <|
    trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => by
      have frame := frame_processBuilderExitRequest ok
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact keep rfl frame rfl) exitsOk) ?_
  split at last
  · -- From PQ the preregistrations write their own list, then the exit requests run.
    obtain ⟨_, pre, rest⟩ := bind_ok_iff.mp last
    obtain ⟨_, builderPre, exits⟩ := bind_ok_iff.mp rest
    refine trans (foldlM_ok_rel step refl trans ?_ pre) <|
      trans (foldlM_ok_rel step refl trans (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq ok
        exact keep rfl (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl) builderPre) <|
      foldlM_ok_rel step refl trans (fun _ _ _ ok => voluntary ok) exits
    intro a req b ok
    unfold processValidatorPreregistrationRequest at ok
    dsimp only at ok
    repeat' split at ok
    all_goals first
      | cases ok; exact refl _
      | obtain ⟨_, _, eq⟩ := bind_ok_iff.mp ok
        cases eq
        exact keep rfl (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl
  · obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq last
    exact keep rfl (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl

end QueueKept

namespace SamePendingQueue

theorem refl (s : BeaconState preset fork) : SamePendingQueue s s := rfl

theorem proposer {slashing : ProposerSlashing fork}
    (ok : processProposerSlashing config checks state slashing = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.proposer ok).queue

theorem attester {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks state slashing = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.attester ok).queue

theorem voluntary {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks state signed = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.voluntary ok).queue

theorem bls {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.bls ok).queue

theorem deposit {before : fork < .hegota} {deposit : Deposit}
    (electra : .pectra ≤ fork)
    (ok : processDeposit config checks before state deposit = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.deposit electra ok).queue

theorem depositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest state electra request = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.depositRequest ok).queue

theorem withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.withdrawalRequest ok).queue

theorem attestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (electra : .pectra ≤ fork)
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.attestation electra ok).queue

theorem blockExecution {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine state body bellatrix = .ok after) :
    SamePendingQueue state after :=
  (QueueKept.blockExecution ok).queue

end SamePendingQueue

/-- A property of the pending consolidation queue crosses an upgrade.

It holds vacuously before Electra, and the Electra upgrade starts with an empty queue.

The later upgrades before PQ carry the slot, the registry and the queue.

They also carry the earliest consolidation epoch.

The property must cross such a carry.

The PQ upgrade rewrites the assigned epochs of validators.

So the property must cross it by its own proof, or the upgrade must end before PQ. -/
private theorem upgradeNext_pending (P : ∀ {f : Fork}, BeaconState preset f → Prop)
    (vacuous : ∀ {f : Fork} (s : BeaconState preset f), f < .pectra → P s)
    (empty : ∀ t : BeaconState preset .pectra,
      (∀ electra, (t.pendingConsolidations electra).data.toList = []) → P t)
    (carried : ∀ {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
      (electra : .pectra ≤ f) (later : .pectra ≤ g), (g < .izar → f < .izar) → t.slot = s.slot →
      t.validators.data = s.validators.data →
      (t.pendingConsolidations later).data = (s.pendingConsolidations electra).data →
      t.earliestConsolidationEpoch later = s.earliestConsolidationEpoch electra → P s → P t)
    {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : P pre.state) (ok : upgradeNext config checks pre = .ok post)
    (izarCase : (∀ (s : BeaconState preset .hegota) (t : BeaconState preset .izar),
      upgradeToIzar config s = .ok t → P s → P t) ∨ post.val.fork < .izar ∨ .izar ≤ pre.fork) :
    P post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, _, rfl⟩ := ok
    exact vacuous _ (show Fork.altair < .pectra by decide)
  · subst ok; exact vacuous _ (show Fork.bellatrix < .pectra by decide)
  · subst ok; exact vacuous _ (show Fork.shapella < .pectra by decide)
  · subst ok; exact vacuous _ (show Fork.dencun < .pectra by decide)
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, _, queued, compounded⟩ := upgraded
    have kept := QueueKept.fold (fun _ _ _ ok => by
      simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
        Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, _, _, b, balance, _, set, rfl⟩ := ok
      obtain ⟨_, rfl⟩ := setBalance_ok balance
      have same := QueueKept.setValidator set
      exact same) queued
    have kept' := QueueKept.fold (fun _ _ _ ok => by
      unfold queueCompoundingExcess at ok
      split at ok
      · split at ok
        · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp ok)
          rfl
        · cases ok; rfl
      · cases ok; rfl) compounded
    have queue := (kept.trans kept').queue
    apply empty
    intro electra
    unfold SamePendingQueue at queue
    rw [queue]
    simp [carryFields, show ¬ Fork.pectra ≤ .dencun from by decide]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    exact carried (s := state) (show Fork.pectra ≤ .pectra by decide)
      (show Fork.pectra ≤ .fusaka by decide) (fun _ => by decide)
      rfl rfl rfl rfl holds
  · obtain ⟨_, upgraded, rfl⟩ := ok
    unfold upgradeToGloas at upgraded
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨_, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact carried (s := state) (show Fork.pectra ≤ .fusaka by decide)
      (show Fork.pectra ≤ .glamsterdam by decide) (fun _ => by decide)
      rfl rfl rfl rfl holds
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact carried (s := state) (show Fork.pectra ≤ .glamsterdam by decide)
      (show Fork.pectra ≤ .hegota by decide) (fun _ => by decide)
      rfl rfl rfl rfl holds
  -- The upgrade to Izar rewrites the registry; the crossing case carries the property.
  · obtain ⟨_, upgraded, rfl⟩ := ok
    rcases izarCase with crossed | beforeIzar | late
    · exact crossed _ _ upgraded holds
    · exact (Nat.lt_irrefl _ beforeIzar).elim
    · exact (Nat.not_le_of_lt (by decide : Fork.hegota < .izar) late).elim
  -- The upgrade to PQ carries the registry, the queue and the slot.
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, -, -, -, -, -, -, queue, slot, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, earliest, -⟩ := upgradeToPq_carry upgraded
    exact carried (s := state) (show Fork.pectra ≤ .izar by decide)
      (show Fork.pectra ≤ .pq by decide) (fun h => absurd h (by dsimp only; decide)) slot validators
      queue earliest holds

/-- Every pending consolidation names a source inside the registry. -/
def PendingSources {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ entry ∈ (s.pendingConsolidations electra).data.toList,
    entry.sourceIndex.toNat < s.validators.data.size

/-- Each validator with an exit keeps its index, and its withdrawable epoch does not decrease.

A validator that is unslashed in the later state was unslashed before.

Its withdrawable epoch is then the same.

Only a slashing moves the withdrawable epoch of an exited validator, and it sets the flag. -/
private def WithdrawalKept {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    ∃ w : Validator, t.validators.data[i]? = some w ∧ v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
      (w.slashed = false → v.slashed = false ∧ w.withdrawableEpoch = v.withdrawableEpoch)

/-- Each validator with an assigned exit keeps exactly its withdrawable epoch. -/
private def WithdrawalExact {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    ∃ w : Validator, t.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch

/-- Each validator without an assigned exit keeps its withdrawable epoch.

Otherwise it gets one after `bound`. -/
private def WithdrawalUnassigned {f g : Fork} (bound : Nat) (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.exitEpoch = FAR_FUTURE_EPOCH →
    ∃ w : Validator, t.validators.data[i]? = some w ∧
      (w.withdrawableEpoch = v.withdrawableEpoch ∨ bound < w.withdrawableEpoch.toNat)

namespace WithdrawalKept

/-- A later state with the same validators keeps every withdrawable epoch. -/
private theorem of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data := by rfl) : WithdrawalKept s t := by
  intro i v found _
  exact ⟨v, by rw [same]; exact found, UInt64.le_refl _, fun unslashed => ⟨unslashed, rfl⟩⟩

private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : WithdrawalKept s t) (two : WithdrawalKept t u)
    (life : RegistryLifecycle s t) : WithdrawalKept s u := by
  intro i v found assigned
  obtain ⟨w, middle, bound, exact⟩ := one i v found assigned
  obtain ⟨w', middle', kept⟩ := life.validators i v found
  have same : w' = w := Option.some.inj (middle'.symm.trans middle)
  subst w'
  obtain ⟨z, final, bound', exact'⟩ :=
    two i w middle (by rw [kept.exitEpoch assigned]; exact assigned)
  refine ⟨z, final, UInt64.le_trans bound bound', fun unslashed => ?_⟩
  obtain ⟨between, later⟩ := exact' unslashed
  obtain ⟨first, earlier⟩ := exact between
  exact ⟨first, later.trans earlier⟩

private theorem fold {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)} {xs : List α}
    (kept : ∀ a item b, step a item = .ok b → WithdrawalKept a b)
    (life : ∀ a item b, step a item = .ok b → RegistryLifecycle a b)
    (ok : xs.foldlM step state = .ok after) : WithdrawalKept state after := by
  have both := foldlM_ok_invariant
    (fun s => WithdrawalKept state s ∧ RegistryLifecycle state s)
    (fun _ _ _ prior ok =>
      ⟨prior.1.trans (kept _ _ _ ok) prior.2, prior.2.trans (life _ _ _ ok)⟩)
    ⟨of_data, RegistryLifecycle.refl _⟩ ok
  exact both.1

/-- A write that keeps the withdrawable epoch and the slashed flag keeps the withdrawal. -/
private theorem kept_of_same {old v : Validator}
    (withdrawable : v.withdrawableEpoch = old.withdrawableEpoch) (flag : v.slashed = old.slashed)
    (_ : old.exitEpoch ≠ FAR_FUTURE_EPOCH) : old.withdrawableEpoch ≤ v.withdrawableEpoch ∧
      (v.slashed = false → old.slashed = false ∧ v.withdrawableEpoch = old.withdrawableEpoch) :=
  ⟨withdrawable ▸ UInt64.le_refl _, fun unslashed => ⟨flag ▸ unslashed, withdrawable⟩⟩

/-- A write at one position relates each old validator to the new one at its position.

The written validator is related to the old one by `kept`, and every other is kept. -/
private theorem setAt_transport (R : Validator → Validator → Prop) (refl : ∀ w, R w w)
    {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (kept : R old v) :
    ∀ (j : Nat) (w : Validator), state.validators.data[j]? = some w →
      ∃ w', after.validators.data[j]? = some w' ∧ R w w' := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  intro j w read
  by_cases same : j = i
  · subst j
    have eq : w = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    subst w
    refine ⟨v, ?_, kept⟩
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside]
  · refine ⟨w, ?_, refl w⟩
    simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, same, Ne.symm same] using read

private theorem setAt {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (kept : old.exitEpoch ≠ FAR_FUTURE_EPOCH → old.withdrawableEpoch ≤ v.withdrawableEpoch ∧
      (v.slashed = false → old.slashed = false ∧ v.withdrawableEpoch = old.withdrawableEpoch)) :
    WithdrawalKept state after := fun j w read assigned => by
  obtain ⟨w', located, related⟩ := setAt_transport (fun a b => a.exitEpoch ≠ FAR_FUTURE_EPOCH →
      a.withdrawableEpoch ≤ b.withdrawableEpoch ∧
        (b.slashed = false → a.slashed = false ∧ b.withdrawableEpoch = a.withdrawableEpoch))
    (fun w => kept_of_same rfl rfl) found set kept j w read
  exact ⟨w', located, related assigned⟩

private theorem set {i : ValidatorIndex} {old v : Validator}
    (found : getValidator state i = .ok old) (written : state.setValidator i v = .ok after)
    (kept : old.exitEpoch ≠ FAR_FUTURE_EPOCH → old.withdrawableEpoch ≤ v.withdrawableEpoch ∧
      (v.slashed = false → old.slashed = false ∧ v.withdrawableEpoch = old.withdrawableEpoch)) :
    WithdrawalKept state after :=
  setAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) kept

/-- A later state with the same validators keeps every withdrawable epoch exactly. -/
private theorem exact_of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data := by rfl) : WithdrawalExact s t :=
  fun _ v found _ => ⟨v, by rw [same]; exact found, rfl⟩

private theorem exact_trans {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} (one : WithdrawalExact s t)
    (two : WithdrawalExact t u) (life : RegistryLifecycle s t) : WithdrawalExact s u := by
  intro i v found assigned
  obtain ⟨w, middle, equal⟩ := one i v found assigned
  obtain ⟨w', middle', kept⟩ := life.validators i v found
  obtain rfl : w' = w := Option.some.inj (middle'.symm.trans middle)
  obtain ⟨z, final, equal'⟩ := two i w' middle (by rw [kept.exitEpoch assigned]; exact assigned)
  exact ⟨z, final, equal'.trans equal⟩

/-- A write that keeps the withdrawable epoch of an assigned exit keeps it exactly. -/
private theorem exact_setAt {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (kept : old.exitEpoch ≠ FAR_FUTURE_EPOCH → v.withdrawableEpoch = old.withdrawableEpoch) :
    WithdrawalExact state after := fun j w read assigned => by
  obtain ⟨w', located, related⟩ := setAt_transport (fun a b => a.exitEpoch ≠ FAR_FUTURE_EPOCH →
      b.withdrawableEpoch = a.withdrawableEpoch) (fun _ _ => rfl) found set kept j w read
  exact ⟨w', located, related assigned⟩

/-- Starting an exit writes an exit epoch only to a validator that has none.

So it keeps every assigned exit's withdrawable epoch, exactly. -/
private theorem exit_exact {i : ValidatorIndex}
    (ok : initiateValidatorExit config state i = .ok after) :
    WithdrawalKept state after ∧ WithdrawalExact state after := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, written⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact ⟨of_data, exact_of_data⟩
  · have same := (exitQueue_validators_removed queue).1
    have read : getValidatorAt queued i.toNat = .ok v := by
      rw [← getValidator_eq_getValidatorAt]
      exact (getValidator_of_validators_eq same i).trans found
    rw [setValidator_eq_setValidatorAt] at written
    have life : RegistryLifecycle state queued := .of_data (congrArg (·.data) same)
    exact ⟨(of_data (congrArg (·.data) same)).trans
        (setAt read written (fun assigned => False.elim (assigned far))) life,
      exact_trans (exact_of_data (congrArg (·.data) same))
        (exact_setAt read written (fun assigned => False.elim (assigned far))) life⟩

private theorem exit {i : ValidatorIndex}
    (ok : initiateValidatorExit config state i = .ok after) : WithdrawalKept state after :=
  (exit_exact ok).1

private theorem increase {i : ValidatorIndex} {amount : Gwei}
    (ok : increaseBalance state i amount = .ok after) : WithdrawalKept state after :=
  of_data (congrArg (·.data) (increaseBalance_validators ok))

private theorem slash {i : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state i whistleblower = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have kept : after.validators = run.last.validators := by rw [done, run.validators_result]
  have same := kept.trans ((increaseBalance_validators run.lastOk).trans
    ((increaseBalance_validators run.raisedOk).trans (decreaseBalance_validators run.loweredOk)))
  exact (exit run.exitedOk).trans
    ((set run.validatorOk run.markedOk (fun _ => ⟨by
      rw [UInt64.max_def]
      split
      · assumption
      · exact UInt64.le_refl _, fun unslashed => nomatch unslashed⟩)).trans
      (of_data (congrArg (·.data) same))
      (.setValidator run.validatorOk run.markedOk ⟨fun _ => rfl, fun _ => rfl⟩))
    (registryLifecycle_initiateValidatorExit run.exitedOk)

/-- Effective-balance updates write only effective balances. -/
private theorem effectiveUpdates
    (ok : processEffectiveBalanceUpdates state = .ok after) : WithdrawalKept state after := by
  -- The withdrawals compose only along a registry lifecycle, so the pass carries both.
  refine (processEffectiveBalanceUpdates_induction
    (fun s => WithdrawalKept state s ∧ RegistryLifecycle state s)
    (fun _ _ _ prior ok => ?_) ⟨of_data, RegistryLifecycle.refl _⟩ ok).1
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  have life : RegistryLifecycle _ _ := .setValidatorAt found set ⟨fun _ => rfl, fun _ => rfl⟩
  exact ⟨prior.1.trans (setAt found set (kept_of_same rfl rfl)) prior.2, prior.2.trans life⟩

/-- A switch to compounding credentials writes only the credentials and a balance. -/
private theorem compounding {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator state electra index = .ok after) :
    WithdrawalKept state after := by
  rcases switchToCompoundingValidator_run_or_credentials ok with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr => exact set rRead rWrite (kept_of_same rfl rfl)
  exact (set run.validatorOk run.switchedOk (kept_of_same rfl rfl)).trans
    (of_data (congrArg (·.data) (queueExcessActiveBalance_validators run.queuedOk)))
    (.setValidator run.validatorOk run.switchedOk ⟨fun _ => rfl, fun _ => rfl⟩)

/-- A later state with the same validators keeps every unassigned withdrawable epoch. -/
private theorem unassigned_of_data {f g : Fork} {bound : Nat} {s : BeaconState preset f}
    {t : BeaconState preset g} (same : t.validators.data = s.validators.data := by rfl) :
    WithdrawalUnassigned bound s t :=
  fun _ v found _ => ⟨v, by rw [same]; exact found, .inl rfl⟩

/-- An unassigned exit stays so or gets an exact one, so the two relations compose. -/
private theorem unassigned_trans {f g h : Fork} {bound : Nat} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h}
    (one : WithdrawalUnassigned bound s t) (exact : WithdrawalExact t u)
    (two : WithdrawalUnassigned bound t u) : WithdrawalUnassigned bound s u := by
  intro i v found far
  obtain ⟨w, middle, first⟩ := one i v found far
  by_cases still : w.exitEpoch = FAR_FUTURE_EPOCH
  · obtain ⟨z, final, second⟩ := two i w middle still
    refine ⟨z, final, ?_⟩
    rcases second with same | late
    · rw [same]
      exact first
    · exact .inr late
  · obtain ⟨z, final, same⟩ := exact i w middle still
    exact ⟨z, final, by rw [same]; exact first⟩

/-- Take a write that keeps an unassigned exit's withdrawable epoch, or sets it after `bound`.

It relates every validator so. -/
private theorem unassigned_setAt {bound : Nat} {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (kept : old.exitEpoch = FAR_FUTURE_EPOCH →
      v.withdrawableEpoch = old.withdrawableEpoch ∨ bound < v.withdrawableEpoch.toNat) :
    WithdrawalUnassigned bound state after := fun j w read far => by
  obtain ⟨w', located, related⟩ := setAt_transport (fun a b => a.exitEpoch = FAR_FUTURE_EPOCH →
      b.withdrawableEpoch = a.withdrawableEpoch ∨ bound < b.withdrawableEpoch.toNat)
    (fun _ _ => .inl rfl) found set kept j w read
  exact ⟨w', located, related far⟩

/-- Starting an exit sets the withdrawable epoch after the current epoch and both delays.

The exit queue gives an exit after the seed lookahead, and the withdrawal delay adds to it. -/
private theorem unassigned_exit {i : ValidatorIndex}
    (ok : initiateValidatorExit config state i = .ok after) :
    WithdrawalUnassigned ((getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) state after := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawable, queue, summed, written⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact unassigned_of_data
  · have same := (exitQueue_validators_removed queue).1
    have read : getValidatorAt queued i.toNat = .ok v := by
      rw [← getValidator_eq_getValidatorAt]
      exact (getValidator_of_validators_eq same i).trans found
    rw [setValidator_eq_setValidatorAt] at written
    have late : (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < withdrawable.toNat := by
      have after := exitQueue_lt_removed queue
      have sum := (Uint64.addChecked_ok_iff.mp summed).2
      omega
    intro j w read' far
    have moved : queued.validators.data[j]? = some w := by rw [same]; exact read'
    obtain ⟨w', located, related⟩ := setAt_transport (fun a b =>
        a.exitEpoch = FAR_FUTURE_EPOCH →
          b.withdrawableEpoch = a.withdrawableEpoch ∨
            (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
              config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < b.withdrawableEpoch.toNat)
      (fun _ _ => .inl rfl) read written (fun _ => .inr late) j w moved
    exact ⟨w', located, related far⟩

/-- A step that keeps each old validator's slashed flag and withdrawable epoch keeps them all. -/
private theorem of_depositKept {f : Fork} {bound : Nat} {s t : BeaconState preset f}
    (kept : DepositKept s t) :
    WithdrawalKept s t ∧ WithdrawalExact s t ∧ WithdrawalUnassigned bound s t := by
  refine ⟨fun i v found assigned => ?_, fun i v found _ => ?_, fun i v found _ => ?_⟩
  · obtain ⟨w, read, withdrawable, flag⟩ := kept.2.2 i v found
    exact ⟨w, read, kept_of_same withdrawable flag assigned⟩
  · obtain ⟨w, read, withdrawable, -⟩ := kept.2.2 i v found
    exact ⟨w, read, withdrawable⟩
  · obtain ⟨w, read, withdrawable, -⟩ := kept.2.2 i v found
    exact ⟨w, read, .inl withdrawable⟩

/-- From Electra, registry updates write eligibility, activation and new exits only.

So they keep every assigned exit's withdrawable epoch exactly.

They give each newly assigned exit a withdrawable epoch past the seed lookahead and the delay.

From PQ the registry stage is the pass alone; the seat pass is its own stage. -/
private theorem registry_unassigned (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after) :
    WithdrawalKept state after ∧ WithdrawalExact state after ∧
      ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
        v.exitEpoch = FAR_FUTURE_EPOCH →
        ∃ w : Validator, after.validators.data[i]? = some w ∧
          (w.withdrawableEpoch = v.withdrawableEpoch ∨
            (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
              config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < w.withdrawableEpoch.toNat) := by
  let P (s : BeaconState preset fork) : Prop :=
    WithdrawalKept state s ∧ WithdrawalExact state s ∧ RegistryLifecycle state s ∧
      WithdrawalUnassigned ((getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) state s ∧ s.slot = state.slot
  have init : P state :=
    ⟨of_data, exact_of_data, RegistryLifecycle.refl _, unassigned_of_data, rfl⟩
  have step : ∀ (activationEpoch : Epoch) (a : BeaconState preset fork) (index : Nat)
      (b : BeaconState preset fork), P a →
      updateRegistryEntryElectra config activationEpoch a index = .ok b → P b :=
    fun _ a _ b prior ok => by
      have life : RegistryLifecycle a b := by
        simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨v, found, ok⟩ := ok
        split at ok
        · simp only [bind_ok_iff, liftAccessor_ok] at ok
          obtain ⟨_, _, written⟩ := ok
          exact .setValidatorAt found written ⟨fun _ => rfl, fun _ => rfl⟩
        split at ok
        · simp only [bind_ok_iff, liftAccessor_ok] at ok
          obtain ⟨_, _, exited⟩ := ok
          exact registryLifecycle_initiateValidatorExit exited
        split at ok
        · rename_i eligible
          exact .setValidatorAt found (liftAccessor_ok.mp ok)
            ⟨fun h => False.elim (h (activationEpoch_of_isEligibleForActivation eligible)),
              fun _ => rfl⟩
        · cases ok; exact .refl _
      have step : WithdrawalKept a b ∧ WithdrawalExact a b ∧
          WithdrawalUnassigned ((getCurrentEpoch a).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) a b := by
        simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨v, found, ok⟩ := ok
        split at ok
        · simp only [bind_ok_iff, liftAccessor_ok] at ok
          obtain ⟨_, _, written⟩ := ok
          exact ⟨setAt found written (kept_of_same rfl rfl), exact_setAt found written fun _ => rfl,
            unassigned_setAt found written fun _ => .inl rfl⟩
        split at ok
        · simp only [bind_ok_iff, liftAccessor_ok] at ok
          obtain ⟨_, _, exited⟩ := ok
          exact ⟨(exit_exact exited).1, (exit_exact exited).2, unassigned_exit exited⟩
        split at ok
        · exact ⟨setAt found (liftAccessor_ok.mp ok) (kept_of_same rfl rfl),
            exact_setAt found (liftAccessor_ok.mp ok) fun _ => rfl,
            unassigned_setAt found (liftAccessor_ok.mp ok) fun _ => .inl rfl⟩
        · cases ok; exact ⟨of_data, exact_of_data, unassigned_of_data⟩
      have slot : b.slot = a.slot := (frame_updateRegistryEntryElectra ok).slot
      have epoch : getCurrentEpoch a = getCurrentEpoch state := by
        simp only [getCurrentEpoch, prior.2.2.2.2]
      exact ⟨prior.1.trans step.1 prior.2.2.1, exact_trans prior.2.1 step.2.1 prior.2.2.1,
        prior.2.2.1.trans life,
        unassigned_trans prior.2.2.2.1 step.2.1 (by rw [← epoch]; exact step.2.2),
        slot.trans prior.2.2.2.2⟩
  -- From Electra, PQ included, the registry stage is the pass over the entries.
  have all := processRegistryUpdates_invariant_of_electra electra P
    (fun activationEpoch _ => step activationEpoch) init ok
  refine ⟨all.1, all.2.1, fun i v read far => ?_⟩
  obtain ⟨w, last, kept | late⟩ := all.2.2.2.1 i v read far
  · exact ⟨w, last, .inl kept⟩
  · exact ⟨w, last, .inr late⟩

/-- From Electra, registry updates write eligibility, activation and new exits only.

So they also keep every assigned exit's withdrawable epoch exactly. -/
private theorem registry_exact (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after) :
    WithdrawalKept state after ∧ WithdrawalExact state after :=
  ⟨(registry_unassigned electra ok).1, (registry_unassigned electra ok).2.1⟩

/-- From Electra, registry updates write eligibility, activation and new exits only. -/
private theorem registry (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after) : WithdrawalKept state after :=
  (registry_exact electra ok).1

private theorem append {v : Validator}
    (added : after.validators.data = state.validators.data.push v) :
    WithdrawalKept state after := by
  intro i old found _
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨old, ?_, UInt64.le_refl _, fun unslashed => ⟨unslashed, rfl⟩⟩
  simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

private theorem deposit {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks state deposit = .ok after) :
    WithdrawalKept state after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact of_data
  · exact increase raised
  · exact append (addValidatorToRegistry_validators_eq_push added)
  -- From PQ the new validator of a legacy deposit exits at once, at the end of the registry.
  · exact append (exitAtOnce_spec added position read written).1

/-- Pending deposits raise balances or append validators. -/
private theorem pendingDeposits {electra : .pectra ≤ fork}
    (ok : processPendingDeposits config checks state electra = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  exact (fold (fun _ _ _ => deposit) (fun _ _ _ => registryLifecycle_applyPendingDeposit)
    run.applies :)

/-- A proposer slashing moves the withdrawable epoch only of the validator it slashes. -/
private theorem proposer {slashing : ProposerSlashing fork}
    (ok : processProposerSlashing config checks state slashing = .ok after) :
    WithdrawalKept state after := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact slash slashed

/-- An attester slashing moves the withdrawable epochs only of the validators it slashes. -/
private theorem attester {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks state slashing = .ok after) :
    WithdrawalKept state after := by
  have one {a b : BeaconState preset fork × Bool} {i : ValidatorIndex}
      (ok : slashIfSlashable config a i = .ok b) : WithdrawalKept a.1 b.1 := by
    obtain ⟨s, flag⟩ := a
    obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
    exact run.result_of flag of_data fun _ _ slashed => slash slashed
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  have both := foldlM_ok_invariant
    (fun s : BeaconState preset fork × Bool =>
      WithdrawalKept state s.1 ∧ RegistryLifecycle state s.1)
    (fun _ _ _ prior ok => ⟨prior.1.trans (one ok) prior.2,
      prior.2.trans (registryLifecycle_slashIfSlashable ok)⟩)
    (show WithdrawalKept state (state, false).1 ∧ RegistryLifecycle state (state, false).1 from
      ⟨of_data, .refl _⟩) folded
  exact both.1

/-- A change to execution credentials writes only the credentials. -/
private theorem bls {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks state signed = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have written := run.nextOk
  exact set found written (kept_of_same rfl rfl)

/-- An attestation keeps the validators. -/
private theorem attestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    WithdrawalKept state after :=
  of_data (congrArg (·.data) (processAttestation_registry ok).1)

/-- From Electra, a block deposit keeps every validator or appends one. -/
private theorem blockDeposit {before : fork < .hegota} {deposit : Deposit}
    (electra : .pectra ≤ fork)
    (ok : processDeposit config checks before state deposit = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, _⟩
  · exact of_data
  · exact of_data
  · have data := addValidatorToRegistry_validators_eq_push added
    exact append data
  · exact absurd electra (Nat.not_le_of_lt early)

/-- A deposit request appends a pending deposit only. -/
private theorem depositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest state electra request = .ok after) :
    WithdrawalKept state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
  exact of_data

/-- Queueing for activation writes only the eligibility epoch. -/
private theorem queued_fields {validator queued : Validator}
    (ok : queueForActivation state validator = .ok queued) :
    queued.activationEpoch = validator.activationEpoch ∧ queued.exitEpoch = validator.exitEpoch ∧
      queued.withdrawableEpoch = validator.withdrawableEpoch := by
  unfold queueForActivation at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨rfl, rfl, rfl⟩

/-- Before Electra, registry updates keep every assigned exit's withdrawable epoch exactly. -/
private theorem registry_exact_early (before : fork < .pectra)
    (ok : processRegistryUpdates config state = .ok after) : WithdrawalExact state after := by
  obtain ⟨updated, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra before ok
  -- The first pass queues each entry, then may start its exit.
  have first := foldlM_ok_invariant
    (fun s => WithdrawalExact state s ∧ RegistryLifecycle state s)
    (fun a _ b prior step => by
      simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at step
      obtain ⟨v, found, queued, queuedOk, marked, markedOk, step⟩ := step
      obtain ⟨activation, exit, withdrawable⟩ := queued_fields queuedOk
      have exact₁ : WithdrawalExact a marked := exact_setAt found markedOk fun _ => withdrawable
      have life₁ : RegistryLifecycle a marked :=
        .setValidatorAt found markedOk ⟨fun _ => activation, fun _ => exit⟩
      have both : WithdrawalExact a b ∧ RegistryLifecycle a b := by
        split at step
        · simp only [bind_ok_iff, liftAccessor_ok] at step
          obtain ⟨_, _, exited⟩ := step
          exact ⟨exact_trans exact₁ (exit_exact exited).2 life₁,
            life₁.trans (registryLifecycle_initiateValidatorExit exited)⟩
        · simp only [pure, Except.pure, Except.ok.injEq] at step
          exact step ▸ ⟨exact₁, life₁⟩
      exact ⟨exact_trans prior.1 both.1 prior.2, prior.2.trans both.2⟩)
    ⟨exact_of_data, RegistryLifecycle.refl _⟩ updatedOk
  -- Each activation writes only an activation epoch.
  have second := foldlM_ok_invariant
    (fun s : BeaconState preset fork => ∀ (i : Nat) (v : Validator),
      updated.validators.data[i]? = some v →
        ∃ w : Validator, s.validators.data[i]? = some w ∧
          w.withdrawableEpoch = v.withdrawableEpoch)
    (fun a _ b prior step => by
      simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at step
      obtain ⟨v, found, _, _, set⟩ := step
      rw [setValidator_eq_setValidatorAt] at set
      rw [getValidator_eq_getValidatorAt] at found
      intro i u read
      obtain ⟨w, middle, same⟩ := prior i u read
      obtain ⟨z, final, same'⟩ := setAt_transport
        (fun x y => y.withdrawableEpoch = x.withdrawableEpoch) (fun _ => rfl) found set rfl
        i w middle
      exact ⟨z, final, same'.trans same⟩)
    (fun _ v read => ⟨v, read, rfl⟩) activated
  intro i v found assigned
  obtain ⟨w, middle, same⟩ := first.1 i v found assigned
  obtain ⟨z, final, same'⟩ := second i w middle
  exact ⟨z, final, same'.trans same⟩

end WithdrawalKept

/-- A queued consolidation assigns its source an exit epoch and pushes one entry on the queue.

The exit epoch is assigned when the withdrawal delay is positive.

The reason is that the withdrawal epoch is the exit epoch plus that delay, and fits in 64 bits. -/
theorem queueConsolidation_queued {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∃ (churned written : BeaconState preset fork) (epoch withdrawal : Epoch),
      -- The exit epoch comes from the consolidation churn.
      computeConsolidationEpochAndUpdateChurn config state electra source.effectiveBalance =
        .ok (churned, epoch) ∧
      -- That exit epoch is after the current epoch.
      epoch ≠ FAR_FUTURE_EPOCH ∧ getCurrentEpoch state < epoch ∧
      withdrawal.toNat = epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      -- The source is written over the state the churn returns.
      churned.setValidator sourceIndex
        { source with exitEpoch := epoch, withdrawableEpoch := withdrawal } = .ok written ∧
      -- The new state keeps the validators of the written state.
      after.validators = written.validators ∧
      (after.pendingConsolidations electra).data.toList =
        (state.pendingConsolidations electra).data.toList ++ [⟨sourceIndex, targetIndex⟩] := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have churnOk := run.churned
  have queueEq := (QueueKept.setValidator run.writtenOk).queue
  change run.written.pendingConsolidations = state.pendingConsolidations at queueEq
  have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
  -- The churn places the exit no earlier than the first epoch an exit may take.
  have later : getCurrentEpoch state < run.churn.epoch := by
    apply UInt64.lt_iff_toNat_lt.mpr
    have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
    omega
  refine ⟨_, run.written, run.churn.epoch, run.withdrawal, churnOk, fun eq => ?_, later, sum,
    run.writtenOk, rfl, ?_⟩
  · have bound := run.withdrawal.toNat_lt
    rw [eq] at sum
    have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
    rw [farNat] at sum
    omega
  · show run.pending.data.toList = _
    rw [appendWithinLimit_data run.pendingOk, queueEq, Array.toList_push]

/-- The steps of an epoch do not lower the earliest consolidation epoch.

Only a consolidation request and a PQ booking of consolidation churn write it.

The booking places its amount no earlier than that epoch. -/
private theorem earliestLaws : EpochFrameLaws (preset := preset) (fork := fork)
    fun s t => ∀ electra,
      s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra where
  refl _ _ := UInt64.le_refl _
  trans one two electra := UInt64.le_trans (one electra) (two electra)
  setValidatorAt set _ _ _ _ _ := (QueueKept.setValidatorAt set).advanced.2
  increaseBalance ok := (QueueKept.increase ok).advanced.2
  decreaseBalance ok := (QueueKept.decrease ok).advanced.2
  initiateValidatorExit ok := (QueueKept.exit ok).advanced.2
  addValidatorToRegistry ok _ := (QueueKept.addValidator ok).advanced.2
  bookConsolidation _ _ _ _ _ _ _ _ booked _ := by
    -- The queue places the amount no earlier than its earliest open epoch.
    have placed := (churnQueue_spend booked).1
    rw [UInt64.max_def] at placed
    split at placed
    · exact UInt64.le_trans (by assumption) placed
    · exact placed
  -- From PQ the attesting set update writes only the core entry balance and the sets.
  coreEntryBalance _ _ _ := UInt64.le_refl _
  attestingSets _ _ _ := UInt64.le_refl _
  eth1DataVotes _ _ _ := UInt64.le_refl _
  inactivityScores _ _ _ := UInt64.le_refl _
  slashings _ _ _ := UInt64.le_refl _
  randaoMixes _ _ _ := UInt64.le_refl _
  historicalRoots _ _ _ := UInt64.le_refl _
  historicalSummaries _ _ _ := UInt64.le_refl _
  participationRecords _ _ := UInt64.le_refl _
  pendingConsolidations _ _ _ := UInt64.le_refl _
  syncCommittees _ _ _ _ := UInt64.le_refl _
  proposerLookahead _ _ _ := UInt64.le_refl _
  ptcWindow _ _ _ := UInt64.le_refl _
  preregistrationExpiry _ _ _ := UInt64.le_refl _
  pendingDeposits _ _ _ _ := UInt64.le_refl _

/-- Every epoch stage keeps the earliest consolidation epoch or raises it.

The laws above cover all stages but four, which keep it by their shape. -/
private theorem EpochStage.Edge.consolidationEarliest {stage : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks stage s t) :
    ∀ electra, s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra := by
  have kept (same : t.earliestConsolidationEpoch = s.earliestConsolidationEpoch) :
      ∀ electra, s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra :=
    fun electra => UInt64.le_of_eq (congrFun same electra).symm
  cases stage
  case justification =>
    apply kept
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
  case payments =>
    apply kept
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
    · exact edge ▸ rfl
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · subst edge
      exact earliestLaws.refl _
    · exact earliestLaws.processParticipationRecordUpdates edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact earliestLaws.processPendingDepositsAtFork edge
    · exact edge ▸ earliestLaws.refl _
  all_goals
    exact earliestLaws.epochEdge (by exact ⟨nofun, nofun, nofun, nofun⟩)
      (EpochStage.action_cases.mpr edge)

/-- From Electra, an epoch stage other than the pending consolidations is a frame of the queue.

It keeps the queue, and keeps or raises the earliest consolidation epoch.

It keeps each validator with an assigned exit, every withdrawal and the slot. -/
private theorem EpochStage.Edge.withdrawalFrame {stage : EpochStage}
    {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (edge : EpochStage.Edge config checks stage s t) (other : stage ≠ .pendingConsolidations) :
    QueueAdvanced s t ∧ FiniteExitLifecycle s t ∧ WithdrawalKept s t ∧ t.slot = s.slot := by
  refine ⟨⟨edge.samePendingQueue other, edge.consolidationEarliest⟩, edge.finiteExitLifecycle,
    ?_, edge.slot_eq⟩
  cases stage
  case registry => exact WithdrawalKept.registry electra edge
  case pendingDeposits =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact (WithdrawalKept.of_depositKept (bound := 0) (DepositKept.atFork edge)).1
  case pendingConsolidations => exact absurd rfl other
  case effectiveBalances => exact WithdrawalKept.effectiveUpdates edge
  all_goals exact .of_data (congrArg (·.data)
    (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))

/-- Each activated validator with an assigned exit keeps its index and its assigned epochs.

Its withdrawable epoch does not decrease, and stays the same while it is unslashed.

Each pending source is such a validator.

At PQ a reserve exit writes only a validator that has not activated.

So a block step keeps this relation, though it need not keep every assigned exit. -/
private def SourcesKept {f : Fork} (s t : BeaconState preset f) : Prop :=
  s.validators.data.size ≤ t.validators.data.size ∧
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch s →
      ∃ w : Validator, t.validators.data[i]? = some w ∧ ValidatorLifecycle v w ∧
        v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
        (w.slashed = false → v.slashed = false ∧ w.withdrawableEpoch = v.withdrawableEpoch)

namespace SourcesKept

private theorem of {f : Fork} {s t : BeaconState preset f} (life : FiniteExitLifecycle s t)
    (withdrawal : WithdrawalKept s t) : SourcesKept s t := by
  refine ⟨life.size_le, fun i v found assigned _ => ?_⟩
  obtain ⟨w, read, later⟩ := life.validators i v found assigned
  obtain ⟨w', read', bound, exact⟩ := withdrawal i v found assigned
  rw [read] at read'
  cases read'
  exact ⟨_, read, later, bound, exact⟩

private theorem of_data {f : Fork} {s t : BeaconState preset f}
    (same : t.validators.data = s.validators.data := by rfl) : SourcesKept s t :=
  of (RegistryLifecycle.of_data same).finiteExit (WithdrawalKept.of_data same)

/-- A withdrawal request keeps each activated validator with an assigned exit, at every fork. -/
private theorem withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    SourcesKept state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact of_data
  · exact of (registryLifecycle_initiateValidatorExit exited).finiteExit
      (WithdrawalKept.exit exited)
  · exact of_data (congrArg (·.data) (requestPartialWithdrawal_kept withdrawn).1)

/-- From Izar, an exit request of the parent payload keeps the state or starts an exit. -/
private theorem voluntaryRequest {pq : .izar ≤ fork} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config state pq request = .ok after) :
    SourcesKept state after ∧ after.slot = state.slot := by
  rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
  · exact ⟨of_data, rfl⟩
  · exact ⟨of (registryLifecycle_initiateValidatorExit exited).finiteExit
      (WithdrawalKept.exit exited), (frame_initiateValidatorExit exited).slot⟩

end SourcesKept

/-- A step of a block or an epoch that keeps the pending sources.

It keeps the queue, keeps or raises the earliest consolidation epoch, and keeps the slot. -/
private def SourceStep {f : Fork} (s t : BeaconState preset f) : Prop :=
  QueueAdvanced s t ∧ SourcesKept s t ∧ t.slot = s.slot

private theorem SourceStep.of {f : Fork} {s t : BeaconState preset f} (queue : QueueKept s t)
    (life : FiniteExitLifecycle s t) (withdrawal : WithdrawalKept s t) (slot : t.slot = s.slot) :
    SourceStep s t :=
  ⟨queue.advanced, SourcesKept.of life withdrawal, slot⟩

/-- The requests of the execution layer keep a property that each source step keeps.

The property must also cross each consolidation request. -/
private theorem executionRequests_of (Held : BeaconState preset fork → Prop)
    (sound : ∀ {a b : BeaconState preset fork}, SourceStep a b → Held a → Held b)
    (consolidation : ∀ {a b : BeaconState preset fork} {electra : .pectra ≤ fork}
      {request : ConsolidationRequest},
      processConsolidationRequest config a electra request = .ok b → Held a → Held b)
    {body : BeaconBlockBody preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (holds : Held state) (ok : processExecutionRequests config state body electra = .ok after) :
    Held after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  have first := foldlM_ok_invariant Held (fun _ _ _ h ok => sound (.of
    (QueueKept.depositRequest ok) (registryLifecycle_processDepositRequest ok).finiteExit
    (WithdrawalKept.depositRequest ok) (frame_processDepositRequest ok).slot) h)
    holds deposits
  have second := foldlM_ok_invariant Held (fun _ _ _ h ok => sound
    ⟨(QueueKept.withdrawalRequest ok).advanced, .withdrawalRequest ok,
      (frame_processWithdrawalRequest ok).slot⟩ h)
    first withdrawals
  exact foldlM_ok_invariant Held (fun _ _ _ h ok => consolidation ok h) second consolidations

/-- From Electra, a block keeps a property that each source step keeps, step by step.

The property must also cross each consolidation request.

A block frame does not carry the queue, so each step reads its own queue lemma. -/
private theorem block_of (Held : BeaconState preset fork → Prop)
    (sound : ∀ {a b : BeaconState preset fork}, SourceStep a b → Held a → Held b)
    (consolidation : ∀ {a b : BeaconState preset fork} {electra : .pectra ≤ fork}
      {request : ConsolidationRequest},
      processConsolidationRequest config a electra request = .ok b → Held a → Held b)
    (electra : .pectra ≤ fork) {block : BeaconBlock preset fork} (holds : Held state)
    (ok : processBlock config checks engine state block = .ok after) : Held after := by
  let Kept (a b : BeaconState preset fork) : Prop := Held a → Held b
  have trans {a b c : BeaconState preset fork} (one : Kept a b) (two : Kept b c) : Kept a c :=
    two ∘ one
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  have head : Kept state input :=
    OperationsInput.step_of Kept (fun _ => id) trans
      (fun _ paid => QueueKept.parentPayload_of Kept (fun _ => id) trans
        (fun queue frame validators =>
          sound ⟨queue.advanced, .of_data (congrArg (·.data) validators), frame.slot⟩)
        (fun ok => sound ⟨(QueueKept.withdrawalRequest ok).advanced, .withdrawalRequest ok,
          (frame_processWithdrawalRequest ok).slot⟩)
        (fun ok => consolidation ok)
        (fun ok => sound ⟨(QueueKept.voluntaryRequest ok).advanced,
          (SourcesKept.voluntaryRequest ok).1, (SourcesKept.voluntaryRequest ok).2⟩) paid)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact sound ⟨QueueAdvanced.refl _, .of_data, rfl⟩)
      (fun _ executed => sound ⟨(QueueKept.blockExecution executed).advanced,
        .of_data (congrArg (·.data) (processBlockExecution_validators executed)),
        (frame_processBlockExecution executed).slot⟩)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact sound ⟨QueueAdvanced.refl _, .of_data, rfl⟩)
      (fun _ voted h => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest] at h
        refine sound ?_ h
        exact ⟨QueueAdvanced.refl _, .of_data, rfl⟩)
      started
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of Kept (fun _ => id) trans
      (fun deposited => sound (.of (QueueKept.deposit electra deposited)
        (registryLifecycle_processDeposit deposited).finiteExit
        (WithdrawalKept.blockDeposit electra deposited) (frame_processDeposit deposited).slot))
      (fun exited => sound (.of (QueueKept.voluntary exited)
        (registryLifecycle_processVoluntaryExit exited).finiteExit
        (WithdrawalKept.exit (processVoluntaryExit_initiates exited))
        (frame_processVoluntaryExit exited).slot))
      (fun changed => sound (.of (QueueKept.bls changed)
        (registryLifecycle_processBlsToExecutionChange changed).finiteExit
        (WithdrawalKept.bls changed) (frame_processBlsToExecutionChange changed).slot))
      (fun requested h => executionRequests_of Held sound consolidation h requested) operated
  have tail : Kept last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact sound ⟨QueueAdvanced.refl _, .of_data, rfl⟩
    · cases synced
      exact id
  have p := foldlM_ok_invariant Held (fun _ _ _ h ok => sound (.of (QueueKept.proposer ok)
    (registryLifecycle_processProposerSlashing ok).finiteExit (WithdrawalKept.proposer ok)
    (frame_processProposerSlashing ok).slot) h)
    (head holds) proposersOk
  have a := foldlM_ok_invariant Held (fun _ _ _ h ok => sound (.of (QueueKept.attester ok)
    (registryLifecycle_processAttesterSlashing ok).finiteExit (WithdrawalKept.attester ok)
    (frame_processAttesterSlashing ok).slot) h) p slashingsOk
  have att := foldlM_ok_invariant Held (fun _ _ _ h ok => sound (.of
    (QueueKept.attestation electra ok) (registryLifecycle_processAttestation ok).finiteExit
    (WithdrawalKept.attestation ok) (frame_processAttestation ok).slot) h)
    a attestedOk
  exact tail (rest att)

/-- Two validators equal up to the effective balance agree on the epochs and the flag. -/
private theorem fields_of_withoutEffective {v w : Validator}
    (same : withoutEffective w = withoutEffective v) :
    w.activationEpoch = v.activationEpoch ∧ w.exitEpoch = v.exitEpoch ∧
      w.withdrawableEpoch = v.withdrawableEpoch ∧ w.slashed = v.slashed :=
  ⟨by simpa using congrArg Validator.activationEpoch same,
    by simpa using congrArg Validator.exitEpoch same,
    by simpa using congrArg Validator.withdrawableEpoch same,
    by simpa using congrArg Validator.slashed same⟩

/-- A validator after a pass of consolidations is one before it, up to the effective balance. -/
private theorem PassRegistry.lookup_back {consolidations : List PendingConsolidation}
    {state result : BeaconState preset fork} (kept : PassRegistry consolidations state result)
    {i : Nat} {w : Validator} (found : result.validators.data[i]? = some w) :
    ∃ v, state.validators.data[i]? = some v ∧ withoutEffective w = withoutEffective v := by
  have erased := kept.2.2 i
  rw [found] at erased
  cases read : state.validators.data[i]? with
  | none => simp [read] at erased
  | some v =>
    simp only [read, Option.map_some, Option.some.injEq] at erased
    exact ⟨v, rfl, erased⟩

/-- Distinct pending sources have activated and keep their assigned exit and withdrawal delay. -/
def PendingConsolidationInvariant (config : Config) {fork : Fork}
    (s : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork,
    ((s.pendingConsolidations electra).data.toList.map (·.sourceIndex)).Nodup ∧
    ∀ c ∈ (s.pendingConsolidations electra).data.toList,
      ∃ v : Validator, s.validators.data[c.sourceIndex.toNat]? = some v ∧
        v.activationEpoch ≤ getCurrentEpoch s ∧
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH

namespace PendingConsolidationInvariant

private theorem kept {s t : BeaconState preset fork}
    (holds : PendingConsolidationInvariant config s) (queue : SamePendingQueue s t)
    (sourcesKept : SourcesKept s t) (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) :
    PendingConsolidationInvariant config t := by
  intro electra
  obtain ⟨unique, sources⟩ := holds electra
  unfold SamePendingQueue at queue
  rw [queue]
  refine ⟨unique, fun c mem => ?_⟩
  obtain ⟨v, found, active, ordered, assigned⟩ := sources c mem
  obtain ⟨w, read, later, bound, -⟩ := sourcesKept.2 c.sourceIndex.toNat v found assigned active
  refine ⟨w, read, ?_, ?_, ?_⟩
  · by_cases activation : v.activationEpoch = FAR_FUTURE_EPOCH
    · have bound := w.activationEpoch.toNat_lt
      have active' := UInt64.le_trans active epoch
      simp only [UInt64.le_iff_toNat_le, activation, FAR_FUTURE_EPOCH] at active' ⊢
      have farNat : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 18446744073709551615 := rfl
      rw [farNat] at active'
      omega
    · rw [later.activationEpoch activation]
      exact UInt64.le_trans active epoch
  · rw [later.exitEpoch assigned]
    exact Nat.le_trans ordered (UInt64.le_iff_toNat_le.mp bound)
  · rw [later.exitEpoch assigned]; exact assigned

theorem pendingDeposits (holds : PendingConsolidationInvariant config state)
    {electra : .pectra ≤ fork}
    (ok : processPendingDeposits config checks state electra = .ok after) :
    PendingConsolidationInvariant config after := by
  apply holds.kept (processPendingDeposits_pendingConsolidations ok)
    (.of (registryLifecycle_processPendingDeposits ok).finiteExit
      (WithdrawalKept.pendingDeposits ok))
  rw [show getCurrentEpoch after = getCurrentEpoch state from
    congrArg (computeEpochAtSlot preset) (frame_processPendingDeposits ok).slot]
  exact UInt64.le_refl _

private theorem consolidations (holds : PendingConsolidationInvariant config state)
    {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after) :
    PendingConsolidationInvariant config after := by
  intro witness
  obtain ⟨unique, sources⟩ := holds witness
  obtain ⟨result, _, _, queue⟩ := processPendingConsolidations_pass ok
  have registry := (processPendingConsolidations_kept ok).1
  have epoch : getCurrentEpoch after = getCurrentEpoch state :=
    congrArg (computeEpochAtSlot preset) (frame_processPendingConsolidations ok).slot
  rw [queue, epoch]
  refine ⟨unique.sublist ((List.drop_sublist _ _).map _), fun c mem => ?_⟩
  -- From PQ the pass may raise a target's effective balance; the read fields stay.
  obtain ⟨v, read, active, delayed, assigned⟩ := sources c (List.mem_of_mem_drop mem)
  obtain ⟨w, read', same⟩ := registry.lookup read
  obtain ⟨activation, exit, withdrawable, -⟩ := fields_of_withoutEffective same
  exact ⟨w, read', activation ▸ active, exit ▸ withdrawable ▸ delayed, exit ▸ assigned⟩

private theorem framed (holds : PendingConsolidationInvariant config state)
    (queue : SamePendingQueue state after) (sourcesKept : SourcesKept state after)
    (slot : after.slot = state.slot) : PendingConsolidationInvariant config after := by
  apply holds.kept queue sourcesKept
  rw [show getCurrentEpoch after = getCurrentEpoch state from
    congrArg (computeEpochAtSlot preset) slot]
  exact UInt64.le_refl _

/-- Every epoch stage keeps the invariant.

Pending consolidations have their own lemma above.

Every other stage keeps the queue, the slot and each withdrawal of a validator with an exit. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.pendingConsolidationInvariant
    {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (holds : PendingConsolidationInvariant config s) : PendingConsolidationInvariant config t := by
  by_cases electra : .pectra ≤ fork
  case neg => exact fun witness => absurd witness electra
  by_cases pass : stage = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact holds.consolidations edge
  · obtain ⟨queue, life, withdrawal, slot⟩ := edge.withdrawalFrame electra pass
    exact holds.framed queue.1 (.of life withdrawal) slot

end PendingConsolidationInvariant

/-- From Electra, the unslashed pending sources withdraw in the order of the queue.

Each unslashed source can withdraw no later than each source after it in the queue.

It can also withdraw no later than the withdrawal delay after the earliest consolidation epoch.

Both facts hold at every fork, the PQ upgrade included. -/
def PendingWithdrawOrdered (config : Config) {fork : Fork} (s : BeaconState preset fork)
    (electra : .pectra ≤ fork) : Prop :=
  (s.pendingConsolidations electra).data.toList.Pairwise (fun a b => ∀ v w,
    s.validators.data[a.sourceIndex.toNat]? = some v →
      s.validators.data[b.sourceIndex.toNat]? = some w →
        v.slashed = false → v.withdrawableEpoch ≤ w.withdrawableEpoch) ∧
  ∀ c ∈ (s.pendingConsolidations electra).data.toList, ∀ v,
    s.validators.data[c.sourceIndex.toNat]? = some v → v.slashed = false →
      v.withdrawableEpoch.toNat ≤ (s.earliestConsolidationEpoch electra).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- From Electra, the pending consolidations are in the order of their sources' exits.

It adds four facts about each source to the invariant of the pending consolidations.

- It exits no earlier than each source before it in the queue.
- It exits no later than the earliest consolidation epoch.
- Before Izar, if unslashed, it can withdraw no later than the withdrawal delay after its exit.
  The Izar upgrade can move its exit to the upgrade epoch.
- It can withdraw only after the epoch `bound`.

The unslashed sources also withdraw in the order of the queue (`PendingWithdrawOrdered`). -/
def PendingConsolidationsOrdered (config : Config) (bound : Nat) {fork : Fork}
    (s : BeaconState preset fork) : Prop :=
  PendingConsolidationInvariant config s ∧ ∀ electra : .pectra ≤ fork,
    -- Each source exits no earlier than each source before it in the queue.
    (s.pendingConsolidations electra).data.toList.Pairwise (fun a b => ∀ v w,
      s.validators.data[a.sourceIndex.toNat]? = some v →
        s.validators.data[b.sourceIndex.toNat]? = some w → v.exitEpoch ≤ w.exitEpoch) ∧
    (∀ c ∈ (s.pendingConsolidations electra).data.toList, ∀ v,
      s.validators.data[c.sourceIndex.toNat]? = some v →
        -- It exits no later than the earliest consolidation epoch.
        v.exitEpoch ≤ s.earliestConsolidationEpoch electra ∧
        -- Before Izar, if it is unslashed, it withdraws by the withdrawal delay after its exit.
        (fork < .izar → v.slashed = false → v.withdrawableEpoch.toNat ≤
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
        -- It can withdraw only after the epoch `bound`.
        bound < v.withdrawableEpoch.toNat) ∧
    -- The unslashed sources withdraw in the order of the queue.
    PendingWithdrawOrdered config s electra

/-- Each pending consolidation names two different validators, and its target is in the registry. -/
def PendingApart {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ c ∈ (s.pendingConsolidations electra).data.toList,
    c.sourceIndex ≠ c.targetIndex ∧ c.targetIndex.toNat < s.validators.data.size

/-- The pending consolidations are ordered at the current epoch.

Each names two different validators, and its target is in the registry.

A slot and the upgrades keep it, and so does a block when the withdrawal delay is positive. -/
def PendingConsolidationsSound (config : Config) {f : Fork} (s : BeaconState preset f) : Prop :=
  PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s ∧ PendingApart s

/-- A step that keeps the queue keeps it apart, and the registry only grows. -/
private theorem PendingApart.kept {f : Fork} {s t : BeaconState preset f}
    (queue : SamePendingQueue s t) (size : s.validators.data.size ≤ t.validators.data.size)
    (holds : PendingApart s) : PendingApart t := by
  intro electra c member
  have same : t.pendingConsolidations = s.pendingConsolidations := queue
  rw [same] at member
  exact ⟨(holds electra c member).1, Nat.lt_of_lt_of_le (holds electra c member).2 size⟩

/-- The pass of an epoch keeps a suffix of the queue and the registry, so it keeps it apart. -/
private theorem PendingApart.consolidations {electra : .pectra ≤ fork}
    (holds : PendingApart state) (ok : processPendingConsolidations state electra = .ok after) :
    PendingApart after := by
  intro witness c member
  obtain ⟨_, passed, -, queue⟩ := processPendingConsolidations_pass ok
  rw [queue, passPendingConsolidations_drop passed] at member
  have kept := holds witness c ((List.dropWhile_suffix _).subset member)
  rw [(processPendingConsolidations_kept ok).1.size_eq]
  exact kept

/-- Two different pubkeys found in the registry are at two different indices. -/
private theorem consolidationRequest_indices_ne {state : BeaconState preset fork}
    {p q : Cryptography.Bls.BLSPubkey} {i j : UInt64} (differ : p ≠ q)
    (foundA : (findValidatorByPubkey state p).map (·.val) = some i.toNat)
    (foundB : (findValidatorByPubkey state q).map (·.val) = some j.toNat) :
    i ≠ j := by
  intro same
  subst same
  obtain ⟨a, foundA, indexA⟩ := Option.map_eq_some_iff.mp foundA
  obtain ⟨b, foundB, indexB⟩ := Option.map_eq_some_iff.mp foundB
  obtain rfl : a = b := Fin.ext (indexA.trans indexB.symm)
  unfold findValidatorByPubkey at foundA foundB
  have keyA := (Array.findFinIdx?_eq_some_iff.mp foundA).1
  have keyB := (Array.findFinIdx?_eq_some_iff.mp foundB).1
  simp only [beq_iff_eq] at keyA keyB
  exact differ (keyA.symm.trans keyB)

/-- Each pending consolidation names two different validators, both in the registry. -/
private def QueueInside {f : Fork} (s : BeaconState preset f) : Prop :=
  PendingApart s ∧ PendingSources s

/-- A fold of insertions contains only the keys of its start and the inserted keys. -/
private theorem contains_foldl_insert {α : Type} (key : α → Nat) :
    ∀ (xs : List α) (start : Std.TreeSet Nat) (i : Nat),
      (xs.foldl (fun keys x => keys.insert (key x)) start).contains i →
        start.contains i ∨ ∃ x ∈ xs, key x = i
  | [], _, _, found => .inl found
  | x :: xs, start, i, found => by
    rcases contains_foldl_insert key xs _ i found with found | ⟨y, mem, named⟩
    · rw [Std.TreeSet.contains_insert] at found
      rcases Bool.or_eq_true_iff.mp found with same | found
      · exact .inr ⟨x, List.mem_cons_self, by simpa [Nat.compare_eq_eq] using same⟩
      · exact .inl found
    · exact .inr ⟨y, List.mem_cons_of_mem _ mem, named⟩

/-- An index that the PQ upgrade registers is named by a registration that the upgrade reads.

That registration is one of `getValidatorPqRegistrations pre`.

Those are the registrations that `get_validator_pq_registrations` keeps.

It is the converse of `pqRegisteredIndices_contains`. -/
theorem pqRegisteredIndices_named {pre : BeaconState preset .hegota} {i : Nat}
    (found : (pqRegisteredIndices pre).contains i) :
    ∃ r ∈ getValidatorPqRegistrations pre, r.validatorIndex.toNat = i := by
  unfold pqRegisteredIndices at found
  rw [← Array.foldl_toList] at found
  rcases contains_foldl_insert (fun r : ValidatorPQRegistration => r.validatorIndex.toNat) _ _ i
    found with empty | ⟨r, mem, named⟩
  · simp at empty
  · exact ⟨r, Array.mem_def.mpr mem, named⟩

private theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def]
  split
  · have := UInt64.le_iff_toNat_le.mp ‹_›
    omega
  · have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ‹_›)
    omega

/-- At the PQ upgrade, an unregistered validator exits by the upgrade epoch.

It keeps its activation and its slashed flag.

If it is unslashed, it withdraws by the given delay after the upgrade epoch, or earlier. -/
private theorem upgradePqValidator_assigned {epoch delay : Epoch} {v w : Validator}
    (ok : upgradePqValidator epoch delay false v = .ok w) :
    w.activationEpoch = v.activationEpoch ∧ w.slashed = v.slashed ∧
      w.exitEpoch.toNat = min v.exitEpoch.toNat epoch.toNat ∧
      (v.slashed = true → w.withdrawableEpoch = v.withdrawableEpoch) ∧
      (v.slashed = false → w.withdrawableEpoch.toNat =
        min (epoch.toNat + delay.toNat) v.withdrawableEpoch.toNat) := by
  unfold upgradePqValidator at ok
  cases slashed : v.slashed
  · cases added : Uint64.addChecked epoch delay with
    | error =>
      simp [slashed, added, liftArith, liftAccessor, Except.mapError, bind, Except.bind] at ok
    | ok late =>
      simp [slashed, added, liftArith, liftAccessor, Except.mapError, bind, Except.bind,
        pure, Except.pure] at ok
      subst ok
      have sum := (Uint64.addChecked_ok_iff.mp added).2
      refine ⟨rfl, by simp, toNat_min _ _, fun flagged => by simp at flagged, fun _ => ?_⟩
      simp only [toNat_min, sum, Nat.min_comm]
  · simp [slashed, bind, Except.bind, pure, Except.pure] at ok
    subst ok
    exact ⟨rfl, by simp, toNat_min _ _, fun _ => rfl, fun flagged => by simp at flagged⟩

/-- Each pending consolidation names a source with an exit. -/
private def SourcesExited {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ c ∈ (s.pendingConsolidations electra).data.toList,
    ∃ v, s.validators.data[c.sourceIndex.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- The PQ upgrade keeps the pending consolidations.

The registration filter keeps them; the retargeting case has no instance since pq-orbit dcf80de99.

That is `retarget_pending_operations` (fork.md :163–175 at 3d396fa7a).

The target is in the registry and holds a registration before the upgrade.

The upgrade keeps the slot and the size of the registry. -/
private theorem upgradeToIzar_queue {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    ∃ g : ValidatorIndex → ValidatorIndex,
      (post.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data.map
          (fun c => { c with targetIndex := g c.targetIndex }) ∧
      (∀ i, g i = i ∨ ((g i).toNat < pre.validators.data.size ∧
        ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex = g i)) ∧
      post.slot = pre.slot ∧ post.validators.data.size = pre.validators.data.size := by
  obtain ⟨merged, mid, merge, upgraded, midPost⟩ := upgradeToIzar_merged ok
  obtain ⟨g, queue, moved⟩ := removeUnfinalizedPqRegistrations_retarget merge
  have slot : mid.slot = pre.slot := (upgradeToIzarMerged_builderFields upgraded).1.trans
    (removeUnfinalizedPqRegistrations_frame merge).1
  refine ⟨g, ?_, moved, ?_, upgradeToIzar_validators_size ok⟩
  · rw [← queue]
    subst midPost
    replace upgraded := upgradeToIzarMerged_redraw upgraded
    obtain ⟨_, _, upgraded, -, rfl⟩ := upgraded
    unfold upgradeToIzarMergedLookahead at upgraded
    obtain ⟨validators, -, upgraded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨payments, -, upgraded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨withdrawals, -, upgraded⟩ := bind_ok_iff.mp upgraded
    dsimp only at upgraded
    split at upgraded
    case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
    simp only [pure, Except.pure, bind, Except.bind] at upgraded
    split at upgraded
    · cases upgraded
    simp only [Except.ok.injEq] at upgraded
    subst upgraded
    rfl
  · subst midPost
    exact slot

/-- The Izar upgrade carries the earliest consolidation epoch.

Since spec 1747ff569 it carries both departure queues, and restarts neither.

The registration filter writes neither queue epoch. -/
private theorem upgradeToIzar_earliestConsolidation {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) := by
  obtain ⟨merged, mid, merge, upgraded, midPost⟩ := upgradeToIzar_merged ok
  subst midPost
  obtain ⟨_, _, _, _, _, _, shape⟩ := removeUnfinalizedPqRegistrations_shape merge
  replace upgraded := upgradeToIzarMerged_redraw upgraded
  obtain ⟨_, _, upgraded, -, rfl⟩ := upgraded
  unfold upgradeToIzarMergedLookahead at upgraded
  obtain ⟨validators, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨payments, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨withdrawals, -, upgraded⟩ := bind_ok_iff.mp upgraded
  dsimp only at upgraded
  split at upgraded
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
  simp only [pure, Except.pure, bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  simp only [Except.ok.injEq] at upgraded
  subst upgraded
  rw [shape]

/-- Assume eligible registrations.

Then the Izar upgrade keeps the activation and the flag of a validator with an exit.

Its exit moves to the upgrade epoch at the latest.

If it is unslashed, its withdrawable epoch moves to a cap at the latest.

The cap is the unregistered delay after the upgrade epoch.

The registration filter leaves it alone. -/
private theorem upgradeToIzar_exited {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (eligible : RegisteredValidatorsEligible pre (by decide)) {i : Nat} {v : Validator}
    (found : pre.validators.data[i]? = some v) (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.activationEpoch = v.activationEpoch ∧ w.slashed = v.slashed ∧
      w.exitEpoch.toNat = min v.exitEpoch.toNat (getCurrentEpoch pre).toNat ∧
      (v.slashed = true → w.withdrawableEpoch = v.withdrawableEpoch) ∧
      (v.slashed = false → w.withdrawableEpoch.toNat =
        min ((getCurrentEpoch pre).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
          v.withdrawableEpoch.toNat) := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToIzar_merged ok
  obtain ⟨size, spec⟩ := computeValidators_spec (upgradeToIzar_validators ok merge)
  obtain ⟨x, atMerged, keep⟩ := (removeUnfinalizedPqRegistrations_positions merge).2.2 i v found
  -- The filter of the upgrade keeps the slot, so the epoch, and each registration it keeps.
  have epochEq : getCurrentEpoch (removeUnfinalizedPqRegistrations pre) = getCurrentEpoch pre := rfl
  have filtered := eligible.eligible.removeUnfinalizedPqRegistrations
  obtain ⟨x', atMerged', exits⟩ := removeUnfinalizedPqRegistrations_exits merge i v found
  obtain rfl : x' = x := Option.some.inj (atMerged'.symm.trans atMerged)
  have kept : x'.exitEpoch = v.exitEpoch ∧ x'.withdrawableEpoch = v.withdrawableEpoch :=
    exits.resolve_right fun moved => assigned moved.1
  have inMerged := (Array.getElem?_eq_some_iff.mp atMerged).1
  have inPost : i < post.validators.data.size := by rw [size]; exact inMerged
  -- A registration of the filtered state was one before it, whose validator has no exit.
  have unregistered : (pqRegisteredIndices merged).contains i = false := by
    cases registered : (pqRegisteredIndices merged).contains i
    · rfl
    · obtain ⟨r, member, named⟩ := pqRegisteredIndices_named registered
      obtain ⟨u, read, far, -⟩ :=
        filtered r (by rw [← merge] at member; exact (Array.mem_filter.mp member).1)
      rw [named, found] at read
      cases read
      exact absurd far assigned
  have computed := computeValidators_step (upgradeToIzar_validators ok merge) i inMerged inPost
  rw [unregistered, (Array.getElem?_eq_some_iff.mp atMerged).2,
    removeUnfinalizedPqRegistrations_epoch merge] at computed
  obtain ⟨activation, flag, exit, slashed, unslashed⟩ := upgradePqValidator_assigned computed
  simp only [upgradePqKeys_activationEpoch, upgradePqKeys_slashed, upgradePqKeys_exitEpoch,
    upgradePqKeys_withdrawableEpoch] at activation flag exit slashed unslashed
  refine ⟨_, Array.getElem?_eq_getElem inPost, activation.trans keep.2.2.1, flag.trans keep.2.1,
    by rw [exit, kept.1], fun flagged => ?_, fun flagged => ?_⟩
  · rw [slashed (keep.2.1.trans flagged), kept.2]
  · rw [unslashed (keep.2.1.trans flagged), kept.2]

/-- With eligible registrations, the Izar upgrade keeps each pending consolidation apart.

A moved consolidation names a registered target, which has no exit, and a source with one. -/
private theorem upgradeToIzar_apart {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (eligible : RegisteredValidatorsEligible pre (by decide)) (apart : PendingApart pre)
    (exited : SourcesExited pre) : PendingApart post ∧ PendingSources post := by
  obtain ⟨g, queue, moved, -, size⟩ := upgradeToIzar_queue ok
  have list : ∀ electra : .pectra ≤ Fork.izar, (post.pendingConsolidations electra).data.toList =
      (pre.pendingConsolidations (by decide)).data.toList.map
        (fun c => { c with targetIndex := g c.targetIndex }) :=
    fun _ => by rw [← Array.toList_map]; exact congrArg Array.toList queue
  refine ⟨fun electra c member => ?_, fun electra c member => ?_⟩
  · rw [list electra] at member
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨distinct, inside⟩ := apart (by decide) c mem
    rcases moved c.targetIndex with same | ⟨within, r, registered, named⟩
    · exact ⟨by simpa [same] using distinct, by simpa [same, size] using inside⟩
    · refine ⟨fun equal => ?_, by rw [size]; exact within⟩
      obtain ⟨v, found, assigned⟩ := exited (by decide) c mem
      obtain ⟨u, read, far, -⟩ := eligible.eligible r registered
      dsimp only at equal
      rw [named, ← equal, found] at read
      cases read
      exact assigned far
  · rw [list electra] at member
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨v, found, -⟩ := exited (by decide) c mem
    rw [size]
    exact (Array.getElem?_eq_some_iff.mp found).1

/-- An upgrade that crosses into Izar is the upgrade to Izar of a Heze state. -/
private theorem upgradeNext_izar_cases {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : pre.fork < .izar)
    (late : .izar ≤ post.val.fork) :
    ∃ (state : BeaconState preset .hegota) (upgraded : BeaconState preset .izar),
      pre = ⟨.hegota, state⟩ ∧ post.val = ⟨.izar, upgraded⟩ ∧
        upgradeToIzar config state = .ok upgraded := by
  have izar := upgradeNext_eq_izar_of_crossing computed early late
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ⟨state, _, rfl, rfl, upgraded⟩
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd izar (by dsimp only; decide))
      | cases computed

namespace PendingConsolidationsOrdered

variable {bound : Nat}

private theorem mono {lower : Nat} (holds : PendingConsolidationsOrdered config bound state)
    (le : lower ≤ bound) : PendingConsolidationsOrdered config lower state :=
  ⟨holds.1, fun electra => ⟨(holds.2 electra).1, fun c mem v found =>
    have ⟨opened, exact, late⟩ := (holds.2 electra).2.1 c mem v found
    ⟨opened, exact, Nat.lt_of_le_of_lt le late⟩, (holds.2 electra).2.2⟩⟩

/-- A step keeps the order when it keeps the queue and each source and its withdrawal.

The earliest epoch may rise: a source that exits no later than it still does. -/
private theorem kept {s t : BeaconState preset fork}
    (holds : PendingConsolidationsOrdered config bound s) (queue : QueueAdvanced s t)
    (sourcesKept : SourcesKept s t) (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) :
    PendingConsolidationsOrdered config bound t := by
  refine ⟨holds.1.kept queue.1 sourcesKept epoch, fun electra => ?_⟩
  obtain ⟨sorted, sources, withdrawOrder, capped⟩ := holds.2 electra
  -- A queued source keeps its exit, and its withdrawal moves only if it is slashed.
  have later : ∀ c ∈ (s.pendingConsolidations electra).data.toList, ∀ w,
      t.validators.data[c.sourceIndex.toNat]? = some w → ∃ v,
        s.validators.data[c.sourceIndex.toNat]? = some v ∧ w.exitEpoch = v.exitEpoch ∧
        v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
        (w.slashed = false → v.slashed = false ∧ w.withdrawableEpoch = v.withdrawableEpoch) := by
    intro c mem w now
    obtain ⟨v, found, active, -, far⟩ := (holds.1 electra).2 c mem
    obtain ⟨_, read, life', grown, same⟩ := sourcesKept.2 _ v found far active
    obtain rfl := Option.some.inj (read.symm.trans now)
    exact ⟨v, found, life'.exitEpoch far, grown, same⟩
  have sameQueue : t.pendingConsolidations = s.pendingConsolidations := queue.1
  unfold PendingWithdrawOrdered
  rw [sameQueue]
  refine ⟨sorted.imp_of_mem fun memA memB order v' w' readA readB => ?_,
    fun c mem w now => ?_,
    withdrawOrder.imp_of_mem fun memA memB order v' w' readA readB unslashed => ?_,
    fun c mem w now unslashed => ?_⟩
  · obtain ⟨v, foundA, exitA, -⟩ := later _ memA v' readA
    obtain ⟨w, foundB, exitB, -⟩ := later _ memB w' readB
    rw [exitA, exitB]
    exact order v w foundA foundB
  · obtain ⟨v, found, exit, grown, same⟩ := later c mem w now
    obtain ⟨opened, exact, late⟩ := sources c mem v found
    have grownNat := UInt64.le_iff_toNat_le.mp grown
    refine ⟨?_, fun before unslashed => ?_, by omega⟩
    · rw [exit]
      exact UInt64.le_trans opened (queue.2 electra)
    · obtain ⟨earlier, equal⟩ := same unslashed
      rw [equal, exit]
      exact exact before earlier
  · -- An unslashed source keeps its withdrawal, and a later one only delays its own.
    obtain ⟨v, foundA, -, -, sameA⟩ := later _ memA v' readA
    obtain ⟨w, foundB, -, grownB, -⟩ := later _ memB w' readB
    obtain ⟨earlier, equal⟩ := sameA unslashed
    rw [equal]
    exact UInt64.le_trans (order v w foundA foundB earlier) grownB
  · obtain ⟨v, found, -, -, same⟩ := later c mem w now
    obtain ⟨earlier, equal⟩ := same unslashed
    have raised := UInt64.le_iff_toNat_le.mp (queue.2 electra)
    have bounded := capped c mem v found earlier
    rw [equal]
    omega

/-- A step at one slot keeps the order at the current epoch, under the conditions of `kept`. -/
private theorem framed
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state)
    (step : SourceStep state after) :
    PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after := by
  have epoch : getCurrentEpoch after = getCurrentEpoch state :=
    congrArg (computeEpochAtSlot preset) step.2.2
  rw [epoch]
  exact holds.kept step.1 step.2.1 (by rw [epoch]; exact UInt64.le_refl _)

/-- A step at one slot keeps the order at the current epoch and keeps the queue apart. -/
private theorem sound {a b : BeaconState preset fork} (step : SourceStep a b)
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch a).toNat a ∧ PendingApart a) :
    PendingConsolidationsOrdered config (getCurrentEpoch b).toNat b ∧ PendingApart b :=
  ⟨holds.1.framed step, holds.2.kept step.1.1 step.2.1.1⟩

/-- The pass of an epoch leaves only sources that withdraw after the next epoch.

It stops at an unslashed source that cannot withdraw in the next epoch.

Each later source withdraws no earlier, since the unslashed sources withdraw in queue order. -/
private theorem consolidations {electra : .pectra ≤ fork}
    (holds : PendingConsolidationsOrdered config bound state)
    (ok : processPendingConsolidations state electra = .ok after) :
    PendingConsolidationsOrdered config (max bound (getCurrentEpoch state + 1).toNat) after := by
  refine ⟨holds.1.consolidations ok, fun witness => ?_⟩
  obtain ⟨sorted, sources, withdrawOrder, capped⟩ := holds.2 witness
  have queued := (holds.1 witness).2
  obtain ⟨result, passed, -, queue⟩ := processPendingConsolidations_pass ok
  have earliest : state.earliestConsolidationEpoch witness ≤
      after.earliestConsolidationEpoch witness :=
    earliestLaws.processPendingConsolidations ok witness
  have raised := UInt64.le_iff_toNat_le.mp earliest
  -- From PQ the pass may raise a target's effective balance; the read fields stay.
  have back : ∀ (i : Nat) (v : Validator), after.validators.data[i]? = some v → ∃ u,
      state.validators.data[i]? = some u ∧ v.withdrawableEpoch = u.withdrawableEpoch ∧
        v.slashed = u.slashed ∧ v.exitEpoch = u.exitEpoch := fun i v read => by
    obtain ⟨u, read', same⟩ := (processPendingConsolidations_kept ok).1.lookup_back read
    obtain ⟨-, exit, withdrawable, flag⟩ := fields_of_withoutEffective same
    exact ⟨u, read', withdrawable, flag, exit⟩
  unfold PendingWithdrawOrdered
  rw [queue, passPendingConsolidations_drop passed]
  let stops := fun consolidation : PendingConsolidation =>
    state.validators.data[consolidation.sourceIndex.toNat]?.any fun source =>
      source.slashed || source.withdrawableEpoch ≤ getCurrentEpoch state + 1
  have suffix := List.dropWhile_suffix (l := (state.pendingConsolidations witness).data.toList)
    stops
  refine ⟨(sorted.sublist suffix.sublist).imp fun ordered v w readV readW => ?_,
    fun c mem v found => ?_,
    (withdrawOrder.sublist suffix.sublist).imp fun ordered v w readV readW unslashed => ?_,
    fun c mem v found unslashed => ?_⟩
  · obtain ⟨v', readV', -, -, exitV⟩ := back _ v readV
    obtain ⟨w', readW', -, -, exitW⟩ := back _ w readW
    rw [exitV, exitW]
    exact ordered v' w' readV' readW'
  rotate_left
  · obtain ⟨v', readV', withdrawableV, flagV, -⟩ := back _ v readV
    obtain ⟨w', readW', withdrawableW, -, -⟩ := back _ w readW
    rw [withdrawableV, withdrawableW]
    exact ordered v' w' readV' readW' (flagV ▸ unslashed)
  · obtain ⟨v', found', withdrawable, flag, -⟩ := back _ v found
    have := capped c (suffix.subset mem) v' found' (flag ▸ unslashed)
    rw [withdrawable]
    omega
  have inQueue := suffix.subset mem
  obtain ⟨v', found', withdrawable, flag, exit⟩ := back _ v found
  obtain ⟨opened, exact, late⟩ := sources c inQueue v' found'
  rw [exit, withdrawable, flag]
  refine ⟨UInt64.le_trans opened earliest, exact, Nat.max_lt.mpr ⟨late, ?_⟩⟩
  -- The first source left is unslashed and withdraws after the next epoch.
  obtain ⟨head, tail, split⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem mem)
  have stopped := List.head?_dropWhile_not stops (state.pendingConsolidations witness).data.toList
  rw [split] at stopped
  simp only [List.head?_cons] at stopped
  have headQueued := suffix.subset (split ▸ List.mem_cons_self)
  obtain ⟨u, foundHead, -, -, -⟩ := queued head headQueued
  simp only [stops, foundHead, Option.any_some, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    UInt64.not_le] at stopped
  have waits := UInt64.lt_iff_toNat_lt.mp stopped.2
  -- A later source withdraws no earlier than the first one, which is unslashed.
  have ordered := withdrawOrder.sublist suffix.sublist
  rw [split, List.pairwise_cons] at ordered
  rw [split] at mem
  rcases List.mem_cons.mp mem with rfl | inTail
  · obtain rfl := Option.some.inj (found'.symm.trans foundHead)
    exact waits
  · have := UInt64.le_iff_toNat_le.mp (ordered.1 c inTail u v' foundHead found' stopped.1)
    omega

/-- A consolidation request appends its source, which exits at the new earliest epoch.

That exit is no earlier than any queued exit, and the source withdraws after the current epoch. -/
private theorem queue {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex}
    {source : Validator}
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state)
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (active : source.activationEpoch ≤ getCurrentEpoch state)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after ∧
      (PendingApart state → sourceIndex ≠ targetIndex →
        targetIndex.toNat < state.validators.data.size → PendingApart after) := by
  have frame := frame_queueConsolidation found ok
  have sameEpoch : getCurrentEpoch after = getCurrentEpoch state :=
    congrArg (computeEpochAtSlot preset) frame.slot
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have churnOk := run.churned
  have data := appendWithinLimit_data run.pendingOk
  obtain ⟨churnEarliest, churnRegistry, -⟩ :=
    computeConsolidationEpochAndUpdateChurn_earliest churnOk
  -- The churn call opens no earlier than the queue, and no earlier than the first exit epoch.
  obtain ⟨firstLeNat, earliestLe⟩ := computeConsolidationEpochAndUpdateChurn_first churnOk
  have writtenKept := QueueKept.setValidator run.writtenOk
  have queueEq := writtenKept.queue
  change run.written.pendingConsolidations = state.pendingConsolidations at queueEq
  have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
  have assigned : run.churn.epoch ≠ FAR_FUTURE_EPOCH := by
    intro eq
    have bound := run.withdrawal.toNat_lt
    rw [eq] at sum
    have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
    rw [farNat] at sum
    omega
  have newRead : run.written.validators.data[sourceIndex.toNat]? =
      some { source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal } :=
    getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.writtenOk)
  -- Each queued source has an exit, so it is not the new source and keeps its validator.
  have unchanged : ∀ witness : .pectra ≤ fork,
      ∀ c ∈ (state.pendingConsolidations witness).data.toList,
        run.written.validators.data[c.sourceIndex.toNat]? =
          state.validators.data[c.sourceIndex.toNat]? := by
    intro witness c mem
    have distinct : c.sourceIndex ≠ sourceIndex := by
      intro eq
      obtain ⟨v, read, -, -, assignedOld⟩ := (holds.1 witness).2 c mem
      rw [eq, found] at read
      cases read
      exact assignedOld far
    have same := (getValidator_setValidator_of_ne run.writtenOk distinct).trans
      (getValidator_of_validators_eq churnRegistry c.sourceIndex)
    exact Option.ext fun v => by rw [← getValidator_eq_ok_iff, ← getValidator_eq_ok_iff, same]
  refine ⟨⟨fun witness => ?_, fun witness => ?_⟩,
    fun apart distinct inside witness c member => ?_⟩
  · obtain ⟨unique, sources⟩ := holds.1 witness
    have absent : sourceIndex ∉ ((state.pendingConsolidations witness).data.toList.map
        (·.sourceIndex)) := by
      intro mem
      obtain ⟨c, mem, eq⟩ := List.mem_map.mp mem
      obtain ⟨v, read, _, _, assigned⟩ := sources c mem
      rw [eq, found] at read
      cases read
      exact assigned far
    change (run.pending.data.toList.map (·.sourceIndex)).Nodup ∧ _
    rw [data, queueEq, Array.toList_push]
    refine ⟨?_, ?_⟩
    · simpa [List.map_append, List.nodup_append, unique] using absent
    · intro c mem
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · obtain ⟨v, read, activation, ordered, assigned⟩ := sources c mem
        refine ⟨v, by rw [unchanged witness c mem]; exact read, ?_, ordered, assigned⟩
        change v.activationEpoch ≤ getCurrentEpoch run.written
        rw [show getCurrentEpoch run.written = getCurrentEpoch state from sameEpoch]
        exact activation
      · refine ⟨_, newRead, ?_, Nat.le_of_eq sum.symm, assigned⟩
        change source.activationEpoch ≤ getCurrentEpoch run.written
        rw [show getCurrentEpoch run.written = getCurrentEpoch state from sameEpoch]
        exact active
  · obtain ⟨sorted, sources, withdrawOrder, capped⟩ := holds.2 witness
    have newEarliest : run.written.earliestConsolidationEpoch witness = run.churn.epoch :=
      (congrFun writtenKept.earliest witness).trans churnEarliest
    have earliestNat : (state.earliestConsolidationEpoch witness).toNat ≤ run.churn.epoch.toNat :=
      UInt64.le_iff_toNat_le.mp earliestLe
    rw [sameEpoch]
    change (run.pending.data.toList.Pairwise fun a b => ∀ v w,
        run.written.validators.data[a.sourceIndex.toNat]? = some v →
          run.written.validators.data[b.sourceIndex.toNat]? = some w → v.exitEpoch ≤ w.exitEpoch) ∧
      (∀ c ∈ run.pending.data.toList, ∀ v,
        run.written.validators.data[c.sourceIndex.toNat]? = some v →
        v.exitEpoch ≤ run.written.earliestConsolidationEpoch witness ∧ _ ∧ _) ∧
      (run.pending.data.toList.Pairwise (fun a b => ∀ v w,
        run.written.validators.data[a.sourceIndex.toNat]? = some v →
          run.written.validators.data[b.sourceIndex.toNat]? = some w →
            v.slashed = false → v.withdrawableEpoch ≤ w.withdrawableEpoch) ∧
      ∀ c ∈ run.pending.data.toList, ∀ v,
        run.written.validators.data[c.sourceIndex.toNat]? = some v → v.slashed = false →
          v.withdrawableEpoch.toNat ≤ (run.written.earliestConsolidationEpoch witness).toNat +
            config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    rw [data, queueEq, Array.toList_push, newEarliest, List.pairwise_append,
      List.pairwise_append]
    refine ⟨⟨sorted.imp_of_mem fun memA memB order v w readA readB =>
        order v w (by rwa [unchanged witness _ memA] at readA)
          (by rwa [unchanged witness _ memB] at readB),
      List.pairwise_singleton _ _, fun a memA b memB v w readA readB => ?_⟩,
      fun c mem v read => ?_,
      ⟨withdrawOrder.imp_of_mem fun memA memB order v w readA readB =>
        order v w (by rwa [unchanged witness _ memA] at readA)
          (by rwa [unchanged witness _ memB] at readB),
      List.pairwise_singleton _ _, fun a memA b memB v w readA readB unslashed => ?_⟩,
      fun c mem v read unslashed => ?_⟩
    · rw [List.mem_singleton.mp memB, newRead, Option.some.injEq] at readB
      subst readB
      rw [unchanged witness a memA] at readA
      exact UInt64.le_trans (sources a memA v readA).1 earliestLe
    · rcases List.mem_append.mp mem with mem | mem
      · rw [unchanged witness c mem] at read
        obtain ⟨opened, exact, late⟩ := sources c mem v read
        exact ⟨UInt64.le_trans opened earliestLe, exact, late⟩
      · rw [List.mem_singleton.mp mem, newRead, Option.some.injEq] at read
        subst read
        refine ⟨UInt64.le_refl _, fun _ _ => ?_, ?_⟩ <;> simp only <;> omega
    · -- The new source withdraws the delay after the new earliest epoch, which only grew.
      rw [List.mem_singleton.mp memB, newRead, Option.some.injEq] at readB
      subst readB
      rw [unchanged witness a memA] at readA
      have bounded := capped a memA v readA unslashed
      apply UInt64.le_iff_toNat_le.mpr
      simp only
      omega
    · rcases List.mem_append.mp mem with mem | mem
      · rw [unchanged witness c mem] at read
        have bounded := capped c mem v read unslashed
        omega
      · rw [List.mem_singleton.mp mem, newRead, Option.some.injEq] at read
        subst read
        simp only
        omega
  · -- The queue gains only the new pair.
    change c ∈ run.pending.data.toList at member
    rw [data, queueEq, Array.toList_push] at member
    rcases List.mem_append.mp member with member | member
    · exact ⟨(apart witness c member).1,
        Nat.lt_of_lt_of_le (apart witness c member).2 frame.registryGrows⟩
    · rw [List.mem_singleton.mp member]
      exact ⟨distinct, Nat.lt_of_lt_of_le inside frame.registryGrows⟩

private theorem request {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state ∧
      PendingApart state)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processConsolidationRequest config state electra request = .ok after) :
    PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after ∧
      PendingApart after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact holds
  · exact sound (.of (QueueKept.compounding switched)
      (registryLifecycle_switchToCompoundingValidator switched).finiteExit
      (WithdrawalKept.compounding switched) (frame_switchToCompoundingValidator switched).slot)
      holds
  · have active := accepted.sourceActive
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    have queued := holds.1.queue accepted.sourceAt active.1 accepted.sourceStays delay queued
    -- The target is found in the registry, by its pubkey.
    obtain ⟨found, -, index⟩ := Option.map_eq_some_iff.mp accepted.targetFirst
    have targetInside := found.isLt
    -- The request names two different pubkeys, so two different indices.
    exact ⟨queued.1, queued.2 holds.2 (consolidationRequest_indices_ne accepted.different
      accepted.sourceFirst accepted.targetFirst) (by omega)⟩

/-- Every epoch stage keeps the order for a fixed bound. -/
private theorem stage {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (holds : PendingConsolidationsOrdered config bound s) :
    PendingConsolidationsOrdered config bound t := by
  by_cases electra : .pectra ≤ fork
  case neg =>
    exact ⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩
  by_cases pass : stage = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact (holds.consolidations edge).mono (Nat.le_max_left _ _)
  · obtain ⟨queue, life, withdrawal, slot⟩ := edge.withdrawalFrame electra pass
    exact holds.kept queue (.of life withdrawal) (by
      rw [show getCurrentEpoch t = getCurrentEpoch s from
        congrArg (computeEpochAtSlot preset) slot]
      exact UInt64.le_refl _)

/-- An epoch moves the bound from the current epoch to the next one.

The bound holds up to the pass of the pending consolidations, which raises it. -/
private theorem epoch
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state ∧
      PendingApart state)
    (ok : processEpoch config checks state = .ok after) :
    PendingConsolidationsOrdered config (getCurrentEpoch state + 1).toNat after ∧
      PendingApart after := by
  by_cases electra : .pectra ≤ fork
  case neg =>
    exact ⟨⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩,
      fun witness => absurd witness electra⟩
  -- Before the pass the bound is the current epoch, and after it the next one.
  let Before (rest : List EpochStage) (a : BeaconState preset fork) : Prop :=
    a.slot = state.slot ∧
      (.pendingConsolidations ∈ rest →
        PendingConsolidationsOrdered config (getCurrentEpoch state).toNat a) ∧
      (.pendingConsolidations ∉ rest →
        PendingConsolidationsOrdered config (getCurrentEpoch state + 1).toNat a) ∧
      PendingApart a
  have done : Before [] after := by
    refine (processEpoch_trace ok).induction_on Before
      ⟨rfl, fun _ => holds.1, fun absent =>
        absurd (by simp [EpochStage.epochStages, EpochStage.prefixStages]) absent, holds.2⟩ ?_
    intro k rest a b computed ⟨slot, before, after, apart⟩
    have edge := EpochStage.action_cases.mp computed
    by_cases pass : k = .pendingConsolidations
    · subst pass
      simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
      refine ⟨(frame_processPendingConsolidations edge).slot.trans slot, ?_⟩
      have raised := (before List.mem_cons_self).consolidations edge
      rw [show getCurrentEpoch a = getCurrentEpoch state from
        congrArg (computeEpochAtSlot preset) slot] at raised
      exact ⟨fun _ => raised.mono (Nat.le_max_left _ _),
        fun _ => raised.mono (Nat.le_max_right _ _), apart.consolidations edge⟩
    · have same : (EpochStage.pendingConsolidations ∈ k :: rest) ↔
          .pendingConsolidations ∈ rest := by
        simp only [List.mem_cons, Ne.symm pass, false_or]
      exact ⟨(edge.withdrawalFrame electra pass).2.2.2.trans slot,
        fun present => (before (same.mpr present)).stage edge,
        fun absent => (after (mt same.mp absent)).stage edge,
        apart.kept (edge.withdrawalFrame electra pass).1.1
          (edge.withdrawalFrame electra pass).2.1.size_le⟩
  exact ⟨done.2.2.1 List.not_mem_nil, done.2.2.2⟩

/-- A block keeps the invariant and keeps the queue apart, step by step of the block. -/
private theorem block
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state ∧
      PendingApart state)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after ∧
      PendingApart after := by
  by_cases electra : .pectra ≤ fork
  case neg =>
    exact ⟨⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩,
      fun witness => absurd witness electra⟩
  exact block_of
    (fun a => PendingConsolidationsOrdered config (getCurrentEpoch a).toNat a ∧ PendingApart a)
    sound (fun ok h => request h delay ok) electra holds ok

/-- A slot keeps the order at the current epoch, and an epoch boundary moves the bound.

The epoch boundary is the only case where the current epoch grows, by exactly one. -/
private theorem advance
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch state).toNat state ∧
      PendingApart state)
    (ok : advanceSlot config checks state = .ok after) :
    PendingConsolidationsOrdered config (getCurrentEpoch after).toNat after ∧
      PendingApart after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have first : PendingConsolidationsOrdered config (getCurrentEpoch run.cached).toNat run.cached ∧
      PendingApart run.cached := by
    rw [cachedEq]; exact holds
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch state := by rw [cachedEq]; rfl
  have bounded := run.next.toNat_lt
  have sum := run.next_toNat
  have slotEpoch := getCurrentEpoch_toNat state
  have nextEpoch := getCurrentEpoch_toNat run.result
  simp only at nextEpoch
  have below := Nat.div_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have second : ∃ bound, PendingConsolidationsOrdered config bound run.epoched ∧
      run.epoched.slot = state.slot ∧
      (getCurrentEpoch run.result).toNat ≤ bound ∧ PendingApart run.epoched := by
    obtain ⟨last, epochedOk⟩ | ⟨inside, same⟩ := epochIfLast_cases run.epochedOk
    · refine ⟨_, (epoch first epochedOk).1, ?_, ?_, (epoch first epochedOk).2⟩
      · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
        rw [frame.slot, processJustificationAndFinalization_slot justifiedOk, cachedEq]
      · rw [nextEpoch, nextSlot_epoch_of_boundary sum last, cachedEpoch, UInt64.toNat_add,
          slotEpoch]
        simp only [UInt64.toNat_one]
        omega
    · rw [same]
      refine ⟨_, first.1, by rw [cachedEq], ?_, first.2⟩
      rw [nextEpoch, nextSlot_epoch_of_inside sum inside, cachedEpoch, slotEpoch]
      exact Nat.le_refl _
  obtain ⟨bound, held, slot, le, apart⟩ := second
  refine ⟨(held.kept (t := run.result) ⟨rfl, fun _ => UInt64.le_refl _⟩ (.of_data rfl)
    ?_).mono le, apart.kept rfl (Nat.le_refl _)⟩
  apply UInt64.le_iff_toNat_le.mpr
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  simp only [slot, sum]
  exact Nat.div_le_div_right (Nat.le_succ _)

/-- Assume no pending source is registered.

Then the PQ upgrade keeps the order of exits and the invariant.

A registered validator has no exit, and a pending source has one.

So the filter leaves each source alone, and the upgrade treats it as unregistered.

Its exit moves to the upgrade epoch at the latest.

The move keeps the order of exits.

Its new exit stays below the carried earliest consolidation epoch.

An unslashed source withdraws by the unregistered delay after the upgrade epoch, or earlier.

With that delay at least the withdrawal delay, it withdraws no sooner after its new exit.

The delay is positive, so the source still withdraws after `bound`.

Each withdrawal only moves earlier, to the same cap for every unslashed source.

So the sources keep withdrawing in the order of the queue.

So they also withdraw by the carried earliest epoch plus the delay. -/
private theorem upgradeToIzar_ordered {heze : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config heze = .ok post)
    (holds : PendingConsolidationsOrdered config bound heze ∧ PendingApart heze)
    (eligible : RegisteredValidatorsEligible heze (by decide))
    (aligned : bound ≤ (getCurrentEpoch heze).toNat)
    (delays : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (positive : 0 < config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    PendingConsolidationsOrdered config bound post ∧ PendingApart post := by
  obtain ⟨g, queue, -, slot, -⟩ := upgradeToIzar_queue ok
  have earliest := upgradeToIzar_earliestConsolidation ok
  let move := fun c : PendingConsolidation => { c with targetIndex := g c.targetIndex }
  have list : ∀ electra : .pectra ≤ Fork.izar, (post.pendingConsolidations electra).data.toList =
      (heze.pendingConsolidations (by decide)).data.toList.map move :=
    fun _ => by rw [← Array.toList_map]; exact congrArg Array.toList queue
  have epoch : getCurrentEpoch post = getCurrentEpoch heze := by
    simp only [getCurrentEpoch, slot]
  -- Each pending source keeps its activation and flag, and its epochs move as above.
  have read : ∀ c ∈ (heze.pendingConsolidations (by decide)).data.toList, ∀ w,
      post.validators.data[c.sourceIndex.toNat]? = some w → ∃ v,
      heze.validators.data[c.sourceIndex.toNat]? = some v ∧
      v.activationEpoch ≤ getCurrentEpoch heze ∧
      v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        v.withdrawableEpoch.toNat ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      w.activationEpoch = v.activationEpoch ∧ w.slashed = v.slashed ∧
      w.exitEpoch.toNat = min v.exitEpoch.toNat (getCurrentEpoch heze).toNat ∧
      (v.slashed = true → w.withdrawableEpoch = v.withdrawableEpoch) ∧
      (v.slashed = false → w.withdrawableEpoch.toNat =
        min ((getCurrentEpoch heze).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
          v.withdrawableEpoch.toNat) := by
    intro c mem w now
    obtain ⟨v, found, active, lower, assigned⟩ := (holds.1.1 (by decide)).2 c mem
    obtain ⟨w', now', rest⟩ := upgradeToIzar_exited ok eligible found assigned
    obtain rfl := Option.some.inj (now'.symm.trans now)
    exact ⟨v, found, active, lower, assigned, rest⟩
  have exited : SourcesExited heze := fun electra c mem => by
    obtain ⟨v, found, -, -, assigned⟩ := (holds.1.1 electra).2 c mem
    exact ⟨v, found, assigned⟩
  obtain ⟨sorted, sources, withdrawOrder, capped⟩ := holds.1.2 (by decide)
  refine ⟨⟨fun electra => ?_, fun electra => ?_⟩,
    (upgradeToIzar_apart ok eligible holds.2 exited).1⟩
  · -- The invariant: the queue keeps its sources, and each keeps a delayed withdrawal.
    obtain ⟨unique, -⟩ := holds.1.1 (by decide)
    rw [list electra, List.map_map]
    refine ⟨unique, fun c member => ?_⟩
    obtain ⟨c, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨v, found, -, -, assigned⟩ := (holds.1.1 (by decide)).2 c mem
    obtain ⟨w, now, -⟩ := upgradeToIzar_exited ok eligible found assigned
    obtain ⟨v', found', active, lower, -, activation, -, exit, slashed, unslashed⟩ :=
      read c mem w now
    obtain rfl := Option.some.inj (found.symm.trans found')
    refine ⟨w, now, by rw [activation, epoch]; exact active, ?_, fun reached => ?_⟩
    · cases flagged : v.slashed
      · have := unslashed flagged
        omega
      · rw [slashed flagged]
        omega
    · have distinct : v.exitEpoch.toNat ≠ FAR_FUTURE_EPOCH.toNat :=
        fun same => assigned (UInt64.toNat_inj.mp same)
      have bounded := v.exitEpoch.toNat_lt
      have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
      rw [reached] at exit
      omega
  · unfold PendingWithdrawOrdered
    rw [list electra, earliest]
    refine ⟨List.pairwise_map.mpr (sorted.imp_of_mem
      fun memA memB order v' w' readA readB => ?_), fun c member w now => ?_,
      List.pairwise_map.mpr (withdrawOrder.imp_of_mem
        fun memA memB order v' w' readA readB unslashedA => ?_),
      fun c member w now unslashedW => ?_⟩
    · -- Each exit moves to the upgrade epoch at the latest, which keeps their order.
      obtain ⟨v, foundA, -, -, -, -, -, exitA, -⟩ := read _ memA v' readA
      obtain ⟨w, foundB, -, -, -, -, -, exitB, -⟩ := read _ memB w' readB
      have := UInt64.le_iff_toNat_le.mp (order v w foundA foundB)
      apply UInt64.le_iff_toNat_le.mpr
      omega
    · -- Each exit moves earlier, so it stays below the carried earliest epoch.
      obtain ⟨c, mem, rfl⟩ := List.mem_map.mp member
      obtain ⟨v, found, -, -, -, -, -, exit, slashed, unslashed⟩ := read c mem w now
      obtain ⟨opened, -, late⟩ := sources c mem v found
      have := UInt64.le_iff_toNat_le.mp opened
      refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), fun before => absurd before (by decide),
        ?_⟩
      -- The upgrade epoch is past `bound`, and the delay is positive.
      cases flagged : v.slashed
      · have := unslashed flagged
        omega
      · rw [slashed flagged]
        exact late
    · -- An unslashed withdrawal moves to the earlier of its own and the shared cap.
      obtain ⟨v, foundA, -, -, -, -, flagA, -, -, unslashedV⟩ := read _ memA v' readA
      obtain ⟨w, foundB, -, -, -, -, -, -, slashedW, unslashedW⟩ := read _ memB w' readB
      have earlier : v.slashed = false := flagA ▸ unslashedA
      have := UInt64.le_iff_toNat_le.mp (order v w foundA foundB earlier)
      have := unslashedV earlier
      apply UInt64.le_iff_toNat_le.mpr
      cases flagged : w.slashed
      · have := unslashedW flagged
        omega
      · rw [slashedW flagged]
        omega
    · -- A withdrawal only moves earlier, and the earliest epoch is carried.
      obtain ⟨c, mem, rfl⟩ := List.mem_map.mp member
      obtain ⟨v, found, -, -, -, -, flag, -, -, unslashed⟩ := read c mem w now
      have earlier : v.slashed = false := flag ▸ unslashedW
      have := capped c mem v found earlier
      have := unslashed earlier
      omega

/-- An upgrade keeps the order.

The Izar upgrade needs eligible Heze registrations and a bound no later than its epoch.

It also needs an unregistered delay no shorter than the withdrawal delay. -/
private theorem upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : PendingConsolidationsOrdered config bound pre.state ∧ PendingApart pre.state)
    (eligible : pre.fork < .izar → .izar ≤ post.val.fork →
      ∀ heze : .hegota ≤ pre.fork ∧ pre.fork < .izar, RegisteredValidatorsEligible pre.state heze)
    (aligned : bound ≤ (getCurrentEpoch pre.state).toNat)
    (crossing : pre.fork < .izar → .izar ≤ post.val.fork →
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
        0 < config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : upgradeNext config checks pre = .ok post) :
    PendingConsolidationsOrdered config bound post.val.state ∧ PendingApart post.val.state := by
  by_cases cross : pre.fork < .izar ∧ .izar ≤ post.val.fork
  · obtain ⟨longer, positive⟩ := crossing cross.1 cross.2
    have regs := eligible cross.1 cross.2
    obtain ⟨state, upgraded, rfl, reached, crossed⟩ := upgradeNext_izar_cases ok cross.1 cross.2
    rw [reached]
    exact upgradeToIzar_ordered crossed holds
      (regs ⟨show Fork.hegota ≤ .hegota by decide, show Fork.hegota < .izar by decide⟩)
      aligned longer positive
  have other : post.val.fork < .izar ∨ .izar ≤ pre.fork := by
    by_cases early : pre.fork < .izar
    · exact .inl (Nat.lt_of_not_le fun late => cross ⟨early, late⟩)
    · exact .inr (Nat.le_of_not_lt early)
  exact upgradeNext_pending
    (P := fun s => PendingConsolidationsOrdered config bound s ∧ PendingApart s)
    (fun _ before => ⟨⟨fun electra => absurd electra (Nat.not_le_of_lt before),
      fun electra => absurd electra (Nat.not_le_of_lt before)⟩,
      fun electra => absurd electra (Nat.not_le_of_lt before)⟩)
    (fun _ empty => ⟨⟨fun electra => by simp [empty electra],
      fun electra => by simp [empty electra, PendingWithdrawOrdered]⟩,
      fun electra => by simp [empty electra]⟩)
    (fun {_ _ s t} electra later forks slot validators queue earliest holds => by
      have epoch : getCurrentEpoch t = getCurrentEpoch s := by
        simp only [getCurrentEpoch, slot]
      refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ?_⟩
      · simpa only [queue, validators, epoch] using holds.1.1 electra
      · obtain ⟨sorted, sources, withdrawOrder, capped⟩ := holds.1.2 electra
        unfold PendingWithdrawOrdered
        simp only [queue, validators, earliest]
        refine ⟨sorted, fun c mem v found => ?_, withdrawOrder, capped⟩
        obtain ⟨opened, exact, late⟩ := sources c mem v found
        exact ⟨opened, fun before => exact (forks before), late⟩
      · simpa only [queue, validators] using holds.2 electra)
    holds ok (.inr other)

/-- The upgrades due at a slot keep the order.

The bound must be no later than the epoch, and the Heze registrations must be eligible.

An upgrade to PQ among them needs an unregistered delay no shorter than the withdrawal delay. -/
private theorem upgrades {forked upgraded : ForkedBeaconState preset}
    (holds : PendingConsolidationsOrdered config bound forked.state ∧ PendingApart forked.state)
    (eligible : forked.fork < .izar → .izar ≤ upgraded.fork → ∀ heze : .hegota ≤ forked.fork ∧
      forked.fork < .izar,
      RegisteredValidatorsEligible forked.state heze)
    (aligned : bound ≤ (getCurrentEpoch forked.state).toNat)
    (crossing : forked.fork < .izar → .izar ≤ upgraded.fork →
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
        0 < config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processUpgrades config checks forked = .ok upgraded) :
    PendingConsolidationsOrdered config bound upgraded.state ∧ PendingApart upgraded.state := by
  -- Each state keeps the slot, and the registrations stay eligible until PQ.
  have all := processUpgrades_induction (property := fun z =>
      forked.fork ≤ z.fork ∧ z.state.slot = forked.state.slot ∧
        (z.fork < .izar → .izar ≤ upgraded.fork → ∀ heze : .hegota ≤ z.fork ∧ z.fork < .izar,
          RegisteredValidatorsEligible z.state heze) ∧
        (z.fork ≤ upgraded.fork →
          PendingConsolidationsOrdered config bound z.state ∧ PendingApart z.state))
    (fun {pre post} prior step => by
      obtain ⟨early, slot, eligiblePre, ordered⟩ := prior
      have epoch : getCurrentEpoch pre.state = getCurrentEpoch forked.state :=
        congrArg (computeEpochAtSlot preset) slot
      refine ⟨Nat.le_trans early (Nat.le_of_lt post.property),
        (upgradeFrame_upgradeNext step).slot.trans slot,
        fun before reached heze => upgradeNext_registeredEligible step
          (fun late early => eligiblePre early reached ⟨late, early⟩) heze.1 before,
        fun reached => ?_⟩
      exact upgrade (ordered (Nat.le_trans (Nat.le_of_lt post.property) reached))
        (fun before pq => eligiblePre before (Nat.le_trans pq reached))
        (by rw [epoch]; exact aligned)
        (fun before pq => crossing (Nat.lt_of_le_of_lt early before) (Nat.le_trans pq reached))
        step)
    ⟨Nat.le_refl _, rfl, eligible, fun _ => holds⟩ ok
  exact all.2.2.2 (Nat.le_refl _)

private theorem step {x y : ForkedBeaconState preset}
    (step : Step config checks x y)
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state ∧
      PendingApart x.state)
    (eligible : ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .izar),
      RegisteredValidatorsEligible x.state ⟨heze, before⟩)
    (delays : x.fork < .izar → .izar ≤ y.fork →
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    PendingConsolidationsOrdered config (getCurrentEpoch y.state).toNat y.state ∧
      PendingApart y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgraded⟩ := bind_ok_iff.mp ok
    have initial := advance holds slotOk
    have rest := upgrades (forked := ⟨x.fork, advanced⟩) initial
      (fun before _ heze => advanceSlot_registeredEligible slotOk (eligible heze.1 before))
      (Nat.le_refl _)
      (fun before pq => let longer := delays before pq; ⟨longer, Nat.lt_of_lt_of_le delay longer⟩)
      upgraded
    rw [show getCurrentEpoch y.state = getCurrentEpoch advanced from
      congrArg (computeEpochAtSlot preset) (processUpgrades_slot upgraded)]
    exact rest
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact block holds delay run.processedOk

end PendingConsolidationsOrdered

/-- Assume eligible Heze registrations.

Then the Izar upgrade keeps the activation of each validator with an assigned exit.

A registered validator has no exit, so the upgrade treats this validator as unregistered.

The validator also keeps its slashed flag and an assigned exit. -/
theorem upgradeNext_pq_assigned {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (early : pre.fork < .izar)
    (late : .izar ≤ post.val.fork)
    (eligible : ∀ (heze : .hegota ≤ pre.fork) (before : pre.fork < .izar),
      RegisteredValidatorsEligible pre.state ⟨heze, before⟩)
    (i : Nat) (v : Validator) (found : pre.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, post.val.state.validators.data[i]? = some w ∧
      w.activationEpoch = v.activationEpoch ∧ w.slashed = v.slashed ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨state, upgraded, rfl, reached, crossed⟩ :=
    upgradeNext_izar_cases ok early late
  rw [reached]
  change state.validators.data[i]? = some v at found
  obtain ⟨w, now, activation, flag, exit, -, -⟩ := upgradeToIzar_exited crossed
    (eligible (show Fork.hegota ≤ .hegota by decide) (show Fork.hegota < .izar by decide))
    found assigned
  refine ⟨w, now, activation, flag, fun far => ?_⟩
  -- The new exit is at most the old one, which is below the sentinel.
  have old : v.exitEpoch.toNat < FAR_FUTURE_EPOCH.toNat := by
    have := v.exitEpoch.toNat_lt
    have ne : v.exitEpoch.toNat ≠ FAR_FUTURE_EPOCH.toNat := fun same =>
      assigned (UInt64.toNat_inj.mp same)
    have top : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  rw [far] at exit
  omega

/-- Assume eligible Heze registrations, and a due upgrade into Izar.

Then the upgrade runs at the Izar fork epoch, and every exit it leaves assigned is at most it.

A registered validator has no exit, and the upgrade lowers each other assigned exit to the epoch. -/
theorem upgradeNext_izar_exit_le {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (due : upgradeDue config pre = true) (ok : upgradeNext config checks pre = .ok post)
    (early : pre.fork < .izar) (late : .izar ≤ post.val.fork)
    (eligible : ∀ (heze : .hegota ≤ pre.fork) (before : pre.fork < .izar),
      RegisteredValidatorsEligible pre.state ⟨heze, before⟩) :
    getCurrentEpoch pre.state = config.IZAR_FORK_EPOCH ∧
      ∀ (i : Nat) (w : Validator), post.val.state.validators.data[i]? = some w →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≤ getCurrentEpoch pre.state := by
  obtain ⟨state, upgraded, rfl, reached, crossed⟩ := upgradeNext_izar_cases ok early late
  rw [reached]
  refine ⟨?_, fun i w found assigned => ?_⟩
  · simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true,
      beq_iff_eq] at due
    exact due.2
  change upgraded.validators.data[i]? = some w at found
  change w.exitEpoch ≤ getCurrentEpoch state
  -- The upgrade keeps the registry's size, so the validator was there before it.
  have inside : i < state.validators.data.size := by
    rw [← upgradeToIzar_validators_size crossed]
    exact (Array.getElem?_eq_some_iff.mp found).1
  have before : state.validators.data[i]? = some state.validators.data[i] :=
    Array.getElem?_eq_getElem inside
  by_cases far : state.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH
  · rcases upgradeToIzar_exit_of_far crossed before found far with gone | atEpoch
    · exact absurd gone assigned
    · rw [atEpoch]
      exact UInt64.le_refl _
  · obtain ⟨w', now, -, -, exit, -, -⟩ := upgradeToIzar_exited crossed
      (eligible (show Fork.hegota ≤ .hegota by decide) (show Fork.hegota < .izar by decide))
      before far
    rw [found, Option.some.injEq] at now
    subst now
    exact UInt64.le_iff_toNat_le.mpr (by rw [exit]; exact Nat.min_le_right _ _)

/-- A due upgrade into PQ runs at the PQ fork epoch, and keeps the validators of Izar.

The upgrade to PQ copies the registry, so the exits that the Izar upgrade set stay as they are. -/
theorem upgradeNext_pq_validators_eq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (due : upgradeDue config pre = true) (ok : upgradeNext config checks pre = .ok post)
    (pq : .pq ≤ post.val.fork) :
    getCurrentEpoch pre.state = config.PQ_FORK_EPOCH ∧
      post.val.state.validators.data = pre.state.validators.data := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case izar =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    refine ⟨?_, (upgradeToPq_carry upgraded).1⟩
    simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true,
      beq_iff_eq] at due
    exact due.2
  case pq =>
    simp only [upgradeNext] at ok
    cases ok
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    first
      | (obtain ⟨_, -, rfl⟩ := ok; exact absurd pq (by dsimp only; decide))
      | cases ok

namespace PendingConsolidationsSound

/-- The sound queue keeps the invariant of the pending consolidations. -/
theorem invariant {f : Fork} {s : BeaconState preset f}
    (holds : PendingConsolidationsSound config s) :
    PendingConsolidationInvariant config s :=
  holds.1.1

/-- A block keeps the queue sound, when the withdrawal delay is positive. -/
theorem processBlock (holds : PendingConsolidationsSound config state)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) :
    PendingConsolidationsSound config after :=
  PendingConsolidationsOrdered.block holds delay ok

/-- A slot keeps the queue sound, with the epoch transition when it ends an epoch. -/
theorem advanceSlot (holds : PendingConsolidationsSound config state)
    (ok : advanceSlot config checks state = .ok after) :
    PendingConsolidationsSound config after :=
  PendingConsolidationsOrdered.advance holds ok

/-- The upgrades due at a slot keep the queue sound.

An upgrade to PQ needs eligible Heze registrations.

It also needs a positive unregistered delay, no shorter than the withdrawal delay. -/
theorem processUpgrades {forked upgraded : ForkedBeaconState preset}
    (holds : PendingConsolidationsSound config forked.state)
    (eligible : forked.fork < .izar → .izar ≤ upgraded.fork → ∀ heze : .hegota ≤ forked.fork ∧
      forked.fork < .izar,
      RegisteredValidatorsEligible forked.state heze)
    (crossing : forked.fork < .izar → .izar ≤ upgraded.fork →
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
        0 < config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processUpgrades config checks forked = .ok upgraded) :
    PendingConsolidationsSound config upgraded.state := by
  have rest := PendingConsolidationsOrdered.upgrades holds eligible (Nat.le_refl _) crossing ok
  rw [PendingConsolidationsSound, show getCurrentEpoch upgraded.state = getCurrentEpoch forked.state
    from congrArg (computeEpochAtSlot preset) (processUpgrades_slot ok)]
  exact rest

end PendingConsolidationsSound

/-- An epoch stage keeps the order of the pending consolidations at the current epoch.

So the state before each stage of an epoch has it, up to the pass that moves the bound. -/
theorem EpochStage.Edge.pendingConsolidationsOrdered {stage : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks stage s t)
    (holds : PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s) :
    PendingConsolidationsOrdered config (getCurrentEpoch t).toNat t := by
  by_cases electra : .pectra ≤ fork
  case neg =>
    exact ⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩
  have slot : t.slot = s.slot := by
    by_cases pass : stage = .pendingConsolidations
    · subst pass
      simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
      exact (frame_processPendingConsolidations edge).slot
    · exact (edge.withdrawalFrame electra pass).2.2.2
  rw [show getCurrentEpoch t = getCurrentEpoch s from congrArg (computeEpochAtSlot preset) slot]
  exact holds.stage edge

/-- From genesis, the pending consolidations of a run are ordered.

Each names two different validators, and its target is in the registry. -/
private theorem Run.pendingConsolidationsOrdered_apart {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .izar ≤ x.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state ∧
      PendingApart x.state := by
  revert delays
  induction run with
  | nil =>
    intro _
    have notElectra : ¬ Fork.pectra ≤ _ :=
      Nat.not_le_of_lt (Nat.lt_trans genesis.before (by decide))
    exact ⟨⟨fun electra => absurd electra notElectra, fun electra => absurd electra notElectra⟩,
      fun electra => absurd electra notElectra⟩
  | snoc pre step ih =>
    intro delays
    exact PendingConsolidationsOrdered.step step
      (ih fun pq => delays (Nat.le_trans pq step.chainStep.fork_le))
      (Run.registeredEligible pre genesis) (fun _ pq => delays pq) delay

namespace QueueInside

/-- A step that keeps the queue and does not shrink the registry keeps it inside. -/
private theorem kept {f : Fork} {s t : BeaconState preset f} (queue : SamePendingQueue s t)
    (size : s.validators.data.size ≤ t.validators.data.size) (holds : QueueInside s) :
    QueueInside t := by
  refine ⟨holds.1.kept queue size, fun electra c member => ?_⟩
  have same : t.pendingConsolidations = s.pendingConsolidations := queue
  rw [same] at member
  exact Nat.lt_of_lt_of_le (holds.2 electra c member) size

private theorem sound {a b : BeaconState preset fork} (step : SourceStep a b)
    (holds : QueueInside a) : QueueInside b :=
  kept step.1.1 step.2.1.1 holds

/-- The pass of an epoch keeps a suffix of the queue and the registry. -/
private theorem consolidations {electra : .pectra ≤ fork} (holds : QueueInside state)
    (ok : processPendingConsolidations state electra = .ok after) : QueueInside after := by
  refine ⟨holds.1.consolidations ok, fun witness c member => ?_⟩
  obtain ⟨_, passed, -, queue⟩ := processPendingConsolidations_pass ok
  rw [queue, passPendingConsolidations_drop passed] at member
  rw [(processPendingConsolidations_kept ok).1.size_eq]
  exact holds.2 witness c ((List.dropWhile_suffix _).subset member)

/-- A consolidation request appends a pair of different validators, both in the registry. -/
private theorem request {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processConsolidationRequest config state electra request = .ok after)
    (holds : QueueInside state) : QueueInside after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨sourceIndex, _, targetIndex, _, accepted, queued⟩
  · exact holds
  · exact sound (.of (QueueKept.compounding switched)
      (registryLifecycle_switchToCompoundingValidator switched).finiteExit
      (WithdrawalKept.compounding switched) (frame_switchToCompoundingValidator switched).slot)
      holds
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, pushed⟩ := queueConsolidation_queued delay queued
    have grows := (frame_queueConsolidation accepted.sourceAt queued).registryGrows
    have sourceInside := (Array.getElem?_eq_some_iff.mp accepted.sourceAt).1
    have targetInside := (Array.getElem?_eq_some_iff.mp accepted.targetAt).1
    have distinct := consolidationRequest_indices_ne accepted.different accepted.sourceFirst
      accepted.targetFirst
    have split : ∀ witness : .pectra ≤ fork,
        ∀ c ∈ (after.pendingConsolidations witness).data.toList,
          c ∈ (state.pendingConsolidations witness).data.toList ∨
            c = ⟨sourceIndex, targetIndex⟩ := by
      intro witness c member
      have list : (after.pendingConsolidations witness).data.toList =
          (state.pendingConsolidations witness).data.toList ++ [⟨sourceIndex, targetIndex⟩] :=
        pushed
      rw [list] at member
      simpa using member
    refine ⟨fun witness c member => ?_, fun witness c member => ?_⟩
    · rcases split witness c member with old | rfl
      · exact ⟨(holds.1 witness c old).1, Nat.lt_of_lt_of_le (holds.1 witness c old).2 grows⟩
      · exact ⟨distinct, Nat.lt_of_lt_of_le targetInside grows⟩
    · rcases split witness c member with old | rfl
      · exact Nat.lt_of_lt_of_le (holds.2 witness c old) grows
      · exact Nat.lt_of_lt_of_le sourceInside grows

private theorem block (holds : QueueInside state)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) : QueueInside after := by
  by_cases electra : .pectra ≤ fork
  case neg => exact ⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩
  exact block_of QueueInside sound (fun ok h => request delay ok h) electra holds ok

private theorem epoch (holds : QueueInside state)
    (ok : processEpoch config checks state = .ok after) : QueueInside after := by
  by_cases electra : .pectra ≤ fork
  case neg => exact ⟨fun witness => absurd witness electra, fun witness => absurd witness electra⟩
  refine (processEpoch_trace ok).transport (fun a b => QueueInside a → QueueInside b)
    (fun _ => id) (fun one two => two ∘ one) ?_ holds
  intro k _ a b computed
  have edge := EpochStage.action_cases.mp computed
  by_cases pass : k = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact fun h => h.consolidations edge
  · have frame := edge.withdrawalFrame electra pass
    exact kept frame.1.1 frame.2.1.size_le

private theorem advance (holds : QueueInside state)
    (ok : advanceSlot config checks state = .ok after) : QueueInside after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have first : QueueInside run.cached := by rw [cachedEq]; exact holds
  have second : QueueInside run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact first.epoch epochedOk
    · rw [same]; exact first
  exact second.kept rfl (Nat.le_refl _)

/-- Every upgrade keeps the queue inside, the PQ upgrade included.

The PQ upgrade needs eligible registrations and sources with an exit.

It keeps the pending consolidations, whose targets the filter leaves alone. -/
private theorem upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : QueueInside pre.state)
    (exited : pre.fork < .izar → SourcesExited pre.state ∧
      ∀ heze : .hegota ≤ pre.fork ∧ pre.fork < .izar, RegisteredValidatorsEligible pre.state heze)
    (ok : upgradeNext config checks pre = .ok post) : QueueInside post.val.state := by
  by_cases cross : pre.fork < .izar ∧ .izar ≤ post.val.fork
  · obtain ⟨state, upgraded, rfl, reached, crossed⟩ := upgradeNext_izar_cases ok cross.1 cross.2
    rw [reached]
    obtain ⟨sources, eligible⟩ := exited (show Fork.hegota < .izar by decide)
    exact (upgradeToIzar_apart crossed
      (eligible ⟨show Fork.hegota ≤ .hegota by decide, show Fork.hegota < .izar by decide⟩)
      holds.1 sources)
  have other : post.val.fork < .izar ∨ .izar ≤ pre.fork := by
    by_cases early : pre.fork < .izar
    · exact .inl (Nat.lt_of_not_le fun late => cross ⟨early, late⟩)
    · exact .inr (Nat.le_of_not_lt early)
  exact upgradeNext_pending (P := fun s => QueueInside s)
    (fun _ before => ⟨fun electra => absurd electra (Nat.not_le_of_lt before),
      fun electra => absurd electra (Nat.not_le_of_lt before)⟩)
    (fun _ empty => ⟨fun electra => by simp [empty electra],
      fun electra => by simp [empty electra]⟩)
    (fun {_ _ s t} electra later _ _ validators queue _ holds => by
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simpa only [queue, validators] using holds.1 electra
      · simpa only [queue, validators] using holds.2 electra)
    holds ok (.inr other)

/-- Before Izar, an upgrade keeps the sources with an exit, and the registrations eligible. -/
private theorem upgrade_exited {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (exited : pre.fork < .izar → SourcesExited pre.state ∧
      ∀ heze : .hegota ≤ pre.fork ∧ pre.fork < .izar, RegisteredValidatorsEligible pre.state heze)
    (ok : upgradeNext config checks pre = .ok post) :
    post.val.fork < .izar → SourcesExited post.val.state ∧
      ∀ heze : .hegota ≤ post.val.fork ∧ post.val.fork < .izar, RegisteredValidatorsEligible
        post.val.state heze :=
  fun before => ⟨upgradeNext_pending (P := fun s => SourcesExited s)
    (fun _ early => fun electra => absurd electra (Nat.not_le_of_lt early))
    (fun _ empty => fun electra => by simp [empty electra])
    (fun {_ _ s t} electra later _ _ validators queue _ holds => by
      intro _ c member
      have list : (t.pendingConsolidations _).data.toList =
          (s.pendingConsolidations electra).data.toList := congrArg Array.toList queue
      rw [list] at member
      simpa only [validators] using holds electra c member)
    (exited (Nat.lt_trans post.property before)).1 ok (.inr (.inl before)),
    fun heze => upgradeNext_registeredEligible ok
      (fun late early => (exited early).2 ⟨late, early⟩) heze.1 before⟩

private theorem step {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (holds : QueueInside x.state) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ordered : x.fork < .izar → PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat
      x.state)
    (eligible : ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .izar),
      RegisteredValidatorsEligible x.state ⟨heze, before⟩) :
    QueueInside y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have initial : QueueInside advanced := advance holds slotOk
    -- Before Izar the sources have an exit, by the invariant of the pending consolidations.
    have exited : x.fork < .izar → SourcesExited advanced ∧
        ∀ heze : .hegota ≤ x.fork ∧ x.fork < .izar, RegisteredValidatorsEligible advanced heze := by
      intro before
      have kept := (PendingConsolidationsOrdered.advance ⟨ordered before, holds.1⟩ slotOk).1.1
      refine ⟨fun electra c member => ?_, fun heze =>
        advanceSlot_registeredEligible slotOk (eligible heze.1 before)⟩
      obtain ⟨v, found, -, -, assigned⟩ := (kept electra).2 c member
      exact ⟨v, found, assigned⟩
    exact (processUpgrades_induction (property := fun post => QueueInside post.state ∧
        (post.fork < .izar → SourcesExited post.state ∧
          ∀ heze : .hegota ≤ post.fork ∧ post.fork < .izar, RegisteredValidatorsEligible post.state
            heze))
      (fun h ok => ⟨upgrade h.1 h.2 ok, upgrade_exited h.2 ok⟩)
      (forked := ⟨x.fork, advanced⟩) ⟨initial, exited⟩ upgrades).1
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact block holds delay run.processedOk

end QueueInside

/-- From genesis, each pending consolidation of a run names two different validators.

Both are in the registry, at every fork. -/
private theorem Run.queueInside {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) : QueueInside x.state := by
  induction run with
  | nil =>
    have notElectra : ¬ Fork.pectra ≤ _ :=
      Nat.not_le_of_lt (Nat.lt_trans genesis.before (by decide))
    exact ⟨fun electra => absurd electra notElectra, fun electra => absurd electra notElectra⟩
  | snoc pre step ih =>
    -- Before PQ the run is ordered with no condition on the delays.
    exact QueueInside.step step ih delay
      (fun before => (pre.pendingConsolidationsOrdered_apart genesis delay
        fun pq => absurd pq (Nat.not_le_of_lt before)).1)
      (Run.registeredEligible pre genesis)

/-- From genesis, the pending consolidations of a run are ordered.

Before Izar no pending source can withdraw at the current epoch, whether it is slashed or not.

Past PQ, the unregistered withdrawal delay must be no shorter than the withdrawal delay. -/
theorem Run.pendingConsolidationsOrdered {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .izar ≤ x.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    PendingConsolidationsOrdered config (getCurrentEpoch x.state).toNat x.state :=
  (run.pendingConsolidationsOrdered_apart genesis delay delays).1

/-- From genesis, each pending consolidation of a run has two validators.

Its source is not its target.

A request with equal keys switches credentials instead.

Different keys name different indices. -/
theorem Run.pendingConsolidations_apart {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∀ electra : .pectra ≤ x.fork, ∀ c ∈ (x.state.pendingConsolidations electra).data.toList,
      c.sourceIndex ≠ c.targetIndex :=
  fun electra c member => ((run.queueInside genesis delay).1 electra c member).1

/-- From genesis, each pending consolidation of a run has a target in the registry.

A request finds its target by pubkey in the registry, which only grows. -/
theorem Run.pendingConsolidation_targets {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∀ electra : .pectra ≤ x.fork, ∀ c ∈ (x.state.pendingConsolidations electra).data.toList,
      c.targetIndex.toNat < x.state.validators.data.size :=
  fun electra c member => ((run.queueInside genesis delay).1 electra c member).2

/-- Pending sources are distinct and retain their activation and withdrawal ordering.

When the run reaches Izar, the delays must fit the upgrade.

That is, the unregistered withdrawal delay is no shorter than the withdrawal delay. -/
theorem Run.pendingConsolidation_invariant {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (electra : .pectra ≤ x.fork)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .izar ≤ x.fork → config.UpgradeDelayFits) :
    ((x.state.pendingConsolidations electra).data.toList.map (·.sourceIndex)).Nodup ∧
    ∀ c ∈ (x.state.pendingConsolidations electra).data.toList,
      ∃ v, x.state.validators.data[c.sourceIndex.toNat]? = some v ∧
        v.activationEpoch ≤ getCurrentEpoch x.state ∧
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH :=
  (run.pendingConsolidationsOrdered genesis delay fun pq => (delays pq).delay).1 electra

/-- Every pending consolidation of a state of a run names a source inside the registry. -/
theorem Run.pendingConsolidation_sources {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    PendingSources x.state :=
  (run.queueInside genesis delay).2

/-- From Electra, registry updates preserve the withdrawable epoch of an assigned exit. -/
theorem processRegistryUpdates_withdrawableEpoch_of_assigned
    {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after)
    (i : Nat) (v : Validator) (found : state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w : Validator, after.validators.data[i]? = some w ∧
      w.withdrawableEpoch = v.withdrawableEpoch :=
  (WithdrawalKept.registry_exact electra ok).2 i v found assigned

/-- The registry updates keep the withdrawable epochs of assigned exits. -/
theorem withdrawableKept_processRegistryUpdates {f : Fork} {s t : BeaconState preset f}
    (ok : processRegistryUpdates config s = .ok t) : WithdrawableKept s t := by
  intro i v w old new assigned
  obtain ⟨kept, found, same⟩ : ∃ w : Validator, t.validators.data[i]? = some w ∧
      w.withdrawableEpoch = v.withdrawableEpoch := by
    by_cases electra : .pectra ≤ f
    · exact processRegistryUpdates_withdrawableEpoch_of_assigned electra ok i v old assigned
    · exact WithdrawalKept.registry_exact_early (Nat.lt_of_not_le electra) ok i v old assigned
  rw [new, Option.some.injEq] at found
  subst found
  exact ⟨UInt64.le_of_eq same.symm, .inr same⟩

/-- From Electra, registry updates keep an unassigned exit's withdrawable epoch or set it later. -/
theorem processRegistryUpdates_withdrawableEpoch_of_unassigned_late
    {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after)
    (i : Nat) (v : Validator) (found : state.validators.data[i]? = some v)
    (unassigned : v.exitEpoch = FAR_FUTURE_EPOCH) :
    ∃ w : Validator, after.validators.data[i]? = some w ∧
      (w.withdrawableEpoch = v.withdrawableEpoch ∨
        (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat +
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < w.withdrawableEpoch.toNat ∨
        -- From PQ an unseated entrant exits at once; it was never activated.
        (.pq ≤ fork ∧ v.activationEpoch = FAR_FUTURE_EPOCH ∧
          w.activationEpoch = FAR_FUTURE_EPOCH)) :=
  let ⟨w, read, moved⟩ := (WithdrawalKept.registry_unassigned electra ok).2.2 i v found unassigned
  ⟨w, read, moved.imp_right .inl⟩

/-- From Electra, registry updates keep the withdrawable epoch of an unassigned exit.

Otherwise they give it one after the current epoch. -/
theorem processRegistryUpdates_withdrawableEpoch_of_unassigned
    {preset : Preset} {fork : Fork} {config : Config}
    {state after : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    (_delay : .pq ≤ fork → 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
    (ok : processRegistryUpdates config state = .ok after)
    (i : Nat) (v : Validator) (found : state.validators.data[i]? = some v)
    (unassigned : v.exitEpoch = FAR_FUTURE_EPOCH) :
    ∃ w : Validator, after.validators.data[i]? = some w ∧
      (w.withdrawableEpoch = v.withdrawableEpoch ∨
        getCurrentEpoch state < w.withdrawableEpoch) := by
  -- From Electra, PQ included, the pass sets an exit only through the exit queue.
  obtain ⟨w, found', moved⟩ :=
    (WithdrawalKept.registry_unassigned electra ok).2.2 i v found unassigned
  refine ⟨w, found', ?_⟩
  rcases moved with same | late
  · exact .inl same
  · exact .inr (UInt64.lt_iff_toNat_lt.mpr (by omega))

/-! ## The pending consolidations inside one epoch -/

namespace ConsolidationQueueRise

/-- The queue keeps a list, and each other entry has a source that exits after an epoch.

The invariant of pending consolidations gives that the exit of each source is assigned. -/
def QueueFrom (L : List PendingConsolidation) (e : Epoch) {f : Fork}
    (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, (∀ c ∈ L, c ∈ (s.pendingConsolidations electra).data.toList) ∧
    ∀ c ∈ (s.pendingConsolidations electra).data.toList, c ∈ L ∨
      ∃ w, s.validators.data[c.sourceIndex.toNat]? = some w ∧ e < w.exitEpoch

/-- The queue only grows inside a block.

Each new entry has a source whose exit is assigned after the current epoch.

The exit is assigned when the entry is queued, so it is part of the step.

It is not read from the invariant, which holds only at the states of a run. -/
def Grows {f : Fork} (s t : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f,
    (∀ c ∈ (s.pendingConsolidations electra).data.toList,
      c ∈ (t.pendingConsolidations electra).data.toList) ∧
    ∀ c ∈ (t.pendingConsolidations electra).data.toList,
      c ∈ (s.pendingConsolidations electra).data.toList ∨
        ∃ w, t.validators.data[c.sourceIndex.toNat]? = some w ∧
          getCurrentEpoch s < w.exitEpoch ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- The queue only grows at its end inside a block.

The entries before keep their order.

Each new entry at the end has a source whose exit is assigned after the current epoch.
-/
def Appends {f : Fork} (s t : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∃ added : List PendingConsolidation,
    (t.pendingConsolidations electra).data.toList =
      (s.pendingConsolidations electra).data.toList ++ added ∧
    ∀ c ∈ added, ∃ w, t.validators.data[c.sourceIndex.toNat]? = some w ∧
      getCurrentEpoch s < w.exitEpoch ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- An append grows the queue. -/
private theorem Appends.grows {f : Fork} {s t : BeaconState preset f} (appends : Appends s t) :
    Grows s t := by
  intro electra
  obtain ⟨added, queue, new⟩ := appends electra
  rw [queue]
  refine ⟨fun c member => List.mem_append_left _ member, fun c member => ?_⟩
  rcases List.mem_append.mp member with old | fresh
  · exact .inl old
  · exact .inr (new c fresh)

/-- An append whose new sources are also activated.

A block keeps the assigned epochs of activated validators at every fork, so they compose at PQ.
-/
private def AppendsActive {f : Fork} (s t : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f,
    ((s.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat →
      (t.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat) ∧
    ∃ added : List PendingConsolidation,
    (t.pendingConsolidations electra).data.toList =
      (s.pendingConsolidations electra).data.toList ++ added ∧
    ∀ c ∈ added, ∃ w, t.validators.data[c.sourceIndex.toNat]? = some w ∧
      getCurrentEpoch s < w.exitEpoch ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.activationEpoch ≠ FAR_FUTURE_EPOCH

private theorem AppendsActive.appends {f : Fork} {s t : BeaconState preset f}
    (active : AppendsActive s t) : Appends s t := by
  intro electra
  obtain ⟨-, added, queue, new⟩ := active electra
  exact ⟨added, queue, fun c member =>
    let ⟨w, read, later, assigned, _⟩ := new c member
    ⟨w, read, later, assigned⟩⟩

private theorem AppendsActive.of_same {f : Fork} {s t : BeaconState preset f}
    (queue : .pectra ≤ f → SamePendingQueue s t) : AppendsActive s t := by
  intro electra
  have same : t.pendingConsolidations electra = s.pendingConsolidations electra :=
    congrFun (queue electra) electra
  refine ⟨fun le => by rw [same]; exact le, [], ?_, fun _ member => by simp at member⟩
  rw [same, List.append_nil]

/-- These appends compose: a block keeps both epochs of an activated validator. -/
private theorem AppendsActive.trans {f : Fork} {s u t : BeaconState preset f}
    (one : AppendsActive s u) (two : AppendsActive u t) (life : ActivatedLifecycle u t)
    (slot : u.slot = s.slot) : AppendsActive s t := by
  intro electra
  obtain ⟨size, added, queue, new⟩ := one electra
  obtain ⟨size', added', queue', new'⟩ := two electra
  have epoch : getCurrentEpoch u = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  refine ⟨size' ∘ size, added ++ added', by rw [queue', queue, List.append_assoc],
    fun c member => ?_⟩
  rcases List.mem_append.mp member with old | fresh
  · obtain ⟨w, read, later, assigned, active⟩ := new c old
    obtain ⟨w', read', kept⟩ := life.validators _ w read
    have exit := (kept active).exitEpoch assigned
    have activation := (kept active).activationEpoch active
    exact ⟨w', read', by rw [exit]; exact later, by rw [exit]; exact assigned,
      by rw [activation]; exact active⟩
  · obtain ⟨w, read, later, assigned, active⟩ := new' c fresh
    exact ⟨w, read, epoch ▸ later, assigned, active⟩

/-- A block step: the frame, the activated validators, the lifecycle before PQ and the growth.
-/
def RiseStep {f : Fork} (s t : BeaconState preset f) : Prop :=
  Frame s t ∧ ActivatedLifecycle s t ∧ (f < .pq → RegistryLifecycle s t) ∧ Grows s t

/-- A block step that appends to the queue, at every fork. -/
private def AppendStep {f : Fork} (s t : BeaconState preset f) : Prop :=
  Frame s t ∧ ActivatedLifecycle s t ∧ AppendsActive s t

/-- A step that keeps the queue and the activated validators. -/
private theorem AppendStep.of_activated {f : Fork} {s t : BeaconState preset f}
    (frame : Frame s t) (life : ActivatedLifecycle s t)
    (queue : .pectra ≤ f → SamePendingQueue s t) : AppendStep s t :=
  ⟨frame, life, AppendsActive.of_same queue⟩

/-- A step that keeps the queue. -/
private theorem AppendStep.of_same {f : Fork} {s t : BeaconState preset f} (frame : Frame s t)
    (life : RegistryLifecycle s t) (queue : .pectra ≤ f → SamePendingQueue s t) :
    AppendStep s t :=
  AppendStep.of_activated frame life.activated queue

/-- A step that keeps the registry and the queue. -/
private theorem AppendStep.of_data {f : Fork} {s t : BeaconState preset f} (frame : Frame s t)
    (same : t.validators.data = s.validators.data)
    (queue : .pectra ≤ f → SamePendingQueue s t) : AppendStep s t :=
  AppendStep.of_same frame (RegistryLifecycle.of_data same) queue

/-- Every state is a step to itself. -/
private theorem AppendStep.refl {f : Fork} (s : BeaconState preset f) : AppendStep s s :=
  AppendStep.of_data (Frame.refl s) rfl fun _ => rfl

/-- Steps compose. -/
private theorem AppendStep.trans {f : Fork} {s u t : BeaconState preset f}
    (one : AppendStep s u) (two : AppendStep u t) : AppendStep s t :=
  ⟨one.1.trans two.1, one.2.1.trans two.2.1, one.2.2.trans two.2.2 two.2.1 one.1.slot⟩

/-- A fold of steps is a step. -/
private theorem AppendStep.fold {f : Fork} {s t : BeaconState preset f} {α ε : Type}
    {step : BeaconState preset f → α → Except ε (BeaconState preset f)} {xs : List α}
    (kept : ∀ a item b, step a item = .ok b → AppendStep a b)
    (ok : xs.foldlM step s = .ok t) : AppendStep s t :=
  foldlM_ok_invariant (AppendStep s)
    (fun _ _ _ prior computed => prior.trans (kept _ _ _ computed)) (AppendStep.refl s) ok

/-! ### The steps of a block that grow the queue

Each step has a frame and a lifecycle, and only a consolidation request grows the queue. -/

section AppendSteps

variable {f : Fork} {s t : BeaconState preset f}

private theorem appendStep_processProposerSlashing {slashing : ProposerSlashing f}
    (ok : processProposerSlashing config checks s slashing = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processProposerSlashing ok).toFrame
    (registryLifecycle_processProposerSlashing ok) (fun _ => SamePendingQueue.proposer ok)

private theorem appendStep_processAttesterSlashing {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processAttesterSlashing ok).toFrame
    (registryLifecycle_processAttesterSlashing ok) (fun _ => SamePendingQueue.attester ok)

private theorem appendStep_processAttestation {attestation : Attestation preset f} {parent : Slot}
    (ok : processAttestation config checks s parent attestation = .ok t) : AppendStep s t :=
  AppendStep.of_data (frame_processAttestation ok)
    (congrArg (·.data) (processAttestation_registry ok).1)
    (fun electra => SamePendingQueue.attestation electra ok)

private theorem appendStep_processDeposit {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processDeposit ok).toFrame (registryLifecycle_processDeposit ok)
    (fun electra => SamePendingQueue.deposit electra ok)

private theorem appendStep_processVoluntaryExit {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks s signed = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processVoluntaryExit ok).toFrame
    (registryLifecycle_processVoluntaryExit ok) (fun _ => SamePendingQueue.voluntary ok)

private theorem appendStep_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) : AppendStep s t :=
  AppendStep.of_same (frame_processBlsToExecutionChange ok).toFrame
    (registryLifecycle_processBlsToExecutionChange ok) (fun _ => SamePendingQueue.bls ok)

private theorem appendStep_processDepositRequest {electra : .pectra ≤ f} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) : AppendStep s t :=
  AppendStep.of_data (frame_processDepositRequest ok).toFrame
    (congrArg (·.data) (processDepositRequest_registry_balances ok).1)
    (fun _ => SamePendingQueue.depositRequest ok)

private theorem appendStep_processWithdrawalRequest {electra : .pectra ≤ f}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : AppendStep s t :=
  AppendStep.of_activated (frame_processWithdrawalRequest ok).toFrame
    (activatedLifecycle_processWithdrawalRequest ok)
    (fun _ => SamePendingQueue.withdrawalRequest ok)

/-- From Izar, an exit request of the parent payload keeps the state or starts an exit. -/
private theorem appendStep_processVoluntaryExitRequest {pq : .izar ≤ f}
    {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) : AppendStep s t := by
  have frame : BlockFrame s t := by
    rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exit⟩
    · exact .refl _
    · exact (frame_initiateValidatorExit exit).toBlockFrame
  exact AppendStep.of_activated frame.toFrame (activatedLifecycle_processVoluntaryExitRequest ok)
    (fun _ => (QueueKept.voluntaryRequest ok).queue)

end AppendSteps

section RiseQueue

variable {f : Fork} {s t : BeaconState preset f}

/-- A queued consolidation appends one entry.

It assigns its source an exit after the current epoch. -/
private theorem appends_queueConsolidation {electra : .pectra ≤ f}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (active : source.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (room : (s.pendingConsolidations electra).data.size ≠
      preset.PENDING_CONSOLIDATIONS_LIMIT.toNat)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    AppendsActive s t := by
  obtain ⟨churned, written, epoch, withdrawal, -, assigned, later, -, set, validators, pushed⟩ :=
    queueConsolidation_queued delay ok
  intro electra'
  refine ⟨fun le => ?_, [⟨sourceIndex, targetIndex⟩], pushed, fun c member => ?_⟩
  · -- The request is accepted only below the limit, so the push stays within it.
    have sizes := congrArg List.length pushed
    simp only [Array.length_toList, List.length_append, List.length_singleton] at sizes
    have room' : (s.pendingConsolidations electra').data.size ≠
        preset.PENDING_CONSOLIDATIONS_LIMIT.toNat := room
    omega
  rw [List.mem_singleton] at member
  subst member
  rw [validators]
  exact ⟨_, getValidator_eq_ok_iff.mp (getValidator_setValidator_self set), later, assigned,
    active⟩

/-- An active validator has an activation epoch: `FAR ≤ e < exit` is empty. -/
private theorem activationEpoch_ne_of_active {v : Validator} {e : Epoch}
    (active : isActiveValidator v e = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  intro far
  simp only [isActiveValidator, far, Bool.and_eq_true, decide_eq_true_eq] at active
  have low := UInt64.le_iff_toNat_le.mp active.1
  have high := UInt64.lt_iff_toNat_lt.mp active.2
  have top := v.exitEpoch.toNat_lt
  have value : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  omega

/-- A consolidation request switches credentials or queues a consolidation. -/
private theorem appendStep_processConsolidationRequest {electra : .pectra ≤ f}
    {request : ConsolidationRequest}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processConsolidationRequest config s electra request = .ok t) : AppendStep s t := by
  have frame := (frame_processConsolidationRequest ok).toFrame
  have life := registryLifecycle_processConsolidationRequest ok
  suffices new : AppendsActive s t from ⟨frame, life.activated, new⟩
  clear frame life
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, -, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact AppendsActive.of_same fun _ => rfl
  · exact AppendsActive.of_same fun _ => SamePendingQueue.compounding switched
  · exact appends_queueConsolidation delay (activationEpoch_ne_of_active accepted.sourceActive)
      accepted.room queued

/-- The requests of the execution layer keep the frame, the lifecycle and the queue. -/
private theorem appendStep_processExecutionRequests {body : BeaconBlockBody preset f}
    {electra : .pectra ≤ f ∧ f < .glamsterdam}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processExecutionRequests config s body electra = .ok t) : AppendStep s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  exact (AppendStep.fold (fun _ _ _ ok => appendStep_processDepositRequest ok) deposits).trans <|
    (AppendStep.fold (fun _ _ _ ok =>
      appendStep_processWithdrawalRequest ok) withdrawals).trans
      (AppendStep.fold (fun _ _ _ ok => appendStep_processConsolidationRequest delay ok)
        consolidations)

end RiseQueue

section RiseBlock

variable {f : Fork} {s t : BeaconState preset f}

/-- The operations of a block keep the frame, the lifecycle and the queue. -/
private theorem appendStep_processOperations {body : BeaconBlockBody preset f} {parent : Slot}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processOperations config checks s body parent = .ok t) :
    AppendStep s t := by
  obtain ⟨_, _, _, proposers, attesters, attested, rest⟩ :=
    processOperations_folds_of AppendStep AppendStep.refl (fun one two => one.trans two)
      (fun ok => appendStep_processDeposit ok) (fun ok => appendStep_processVoluntaryExit ok)
      (fun ok => appendStep_processBlsToExecutionChange ok)
      (fun ok => appendStep_processExecutionRequests delay ok) ok
  exact (AppendStep.fold (fun _ _ _ ok => appendStep_processProposerSlashing ok) proposers).trans <|
    (AppendStep.fold (fun _ _ _ ok => appendStep_processAttesterSlashing ok) attesters).trans <|
    (AppendStep.fold (fun _ _ _ ok => appendStep_processAttestation ok) attested).trans rest

/-- A block is one append step, at every fork. -/
private theorem appendStep_wholeBlock {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s block = .ok t) : AppendStep s t := by
  obtain ⟨input, operated, started, operatedOk, -, synced⟩ := processBlock_operationsInput ok
  have head : AppendStep s input :=
    started.step_of AppendStep AppendStep.refl (fun one two => one.trans two)
      (fun _ paid => QueueKept.parentPayload_of AppendStep AppendStep.refl
        (fun one two => one.trans two)
        (fun queue frame validators =>
          AppendStep.of_data frame.toFrame (congrArg (·.data) validators) fun _ => queue.queue)
        (fun ok => appendStep_processWithdrawalRequest ok)
        (fun ok => appendStep_processConsolidationRequest delay ok)
        (fun ok => appendStep_processVoluntaryExitRequest ok) paid)
      (fun headed => by
        have frame := (frame_processBlockHeader headed).toFrame
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact AppendStep.of_data frame rfl fun _ => rfl)
      (fun _ executed => AppendStep.of_data (frame_processBlockExecution executed).toFrame
        (congrArg (·.data) (processBlockExecution_validators executed))
        (fun _ => SamePendingQueue.blockExecution executed))
      (fun revealed => by
        have frame := (frame_processRandao revealed).toFrame
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact AppendStep.of_data frame rfl fun _ => rfl)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        exact AppendStep.of_data (frame_processEth1Data voted).toFrame (by rw [← rest])
          (fun _ => by unfold SamePendingQueue; rw [← rest]))
  -- The sync aggregate runs from Altair to Heze and keeps the queue and the registry.
  have sync : AppendStep operated t := by
    split at synced
    · have frame := (frame_processSyncAggregate synced).toFrame
      obtain ⟨balances, rfl⟩ := processSyncAggregate_eq synced
      exact AppendStep.of_data frame rfl fun _ => rfl
    · cases synced
      exact AppendStep.refl _
  exact head.trans <| (appendStep_processOperations delay operatedOk).trans sync

/-- A block keeps the frame and each activated validator, at every fork.

It appends to the queue of pending consolidations.

Each new source has an assigned exit after the current epoch. -/
theorem appends_processBlock {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s block = .ok t) :
    Frame s t ∧ ActivatedLifecycle s t ∧ Appends s t := by
  obtain ⟨frame, life, appends⟩ := appendStep_wholeBlock delay ok
  exact ⟨frame, life, appends.appends⟩

/-- From Electra, a block keeps the pending consolidations within their limit.

A request is accepted only while the queue is below the limit, at every fork. -/
theorem pendingConsolidations_size_processBlock {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s block = .ok t) (electra : .pectra ≤ f)
    (within : (s.pendingConsolidations electra).data.size ≤
      preset.PENDING_CONSOLIDATIONS_LIMIT.toNat) :
    (t.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat :=
  ((appendStep_wholeBlock delay ok).2.2 electra).1 within

/-- A block keeps the frame and each activated validator, and its queue only grows. -/
theorem grows_processBlock {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s block = .ok t) :
    Frame s t ∧ ActivatedLifecycle s t ∧ Grows s t :=
  let ⟨frame, life, appends⟩ := appends_processBlock delay ok
  ⟨frame, life, appends.grows⟩

/-- A block from Altair keeps the frame, and the lifecycle before PQ.

It appends to the queue of pending consolidations. -/
theorem appendStep_processBlock {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f} (_altair : .altair ≤ f)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s block = .ok t) :
    Frame s t ∧ ActivatedLifecycle s t ∧ (f < .pq → RegistryLifecycle s t) ∧ Appends s t :=
  let ⟨frame, activated, appends⟩ := appends_processBlock delay ok
  ⟨frame, activated, fun beforePq => registryLifecycle_processBlock beforePq ok, appends⟩

/-- A block from Altair keeps the frame, and the lifecycle before PQ; its queue only grows. -/
theorem riseStep_processBlock {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f} (altair : .altair ≤ f)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s block = .ok t) : RiseStep s t :=
  let ⟨frame, activated, life, appends⟩ := appendStep_processBlock altair delay ok
  ⟨frame, activated, life, appends.grows⟩

end RiseBlock

end ConsolidationQueueRise

/-- From Electra, the pending consolidations number at most their limit. -/
def QueueCapped {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f,
    (s.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat

namespace QueueCapped

/-- Before Gloas the limit is part of the type of the list. -/
theorem of_lt_gloas {f : Fork} (s : BeaconState preset f) (early : f < .glamsterdam) :
    QueueCapped s :=
  fun electra => (s.pendingConsolidations electra).bound early

/-- A step that keeps the queue keeps it within the limit. -/
theorem of_same {f : Fork} {s t : BeaconState preset f} (queue : SamePendingQueue s t)
    (holds : QueueCapped s) : QueueCapped t := by
  intro electra
  have same : t.pendingConsolidations = s.pendingConsolidations := queue
  rw [same]
  exact holds electra

/-- A block keeps the queue within the limit, since a request is accepted only below it. -/
theorem processBlock {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (holds : QueueCapped state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine state block = .ok after) : QueueCapped after :=
  fun electra =>
    ConsolidationQueueRise.pendingConsolidations_size_processBlock delay ok electra (holds electra)

/-- An epoch keeps the queue within the limit.

Its pass drops a prefix, and no other stage writes the queue. -/
theorem processEpoch (holds : QueueCapped state)
    (ok : processEpoch config checks state = .ok after) : QueueCapped after := by
  by_cases electra : .pectra ≤ fork
  case neg => exact fun witness => absurd witness electra
  refine (processEpoch_trace ok).transport (fun a b => QueueCapped a → QueueCapped b)
    (fun _ => id) (fun one two => two ∘ one) ?_ holds
  intro k _ a b computed
  have edge := EpochStage.action_cases.mp computed
  by_cases pass : k = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    intro h witness
    obtain ⟨_, -, -, queue⟩ := processPendingConsolidations_pass edge
    have list := congrArg List.length queue
    simp only [List.length_drop, Array.length_toList] at list
    have := h witness
    omega
  · exact of_same (edge.withdrawalFrame electra pass).1.1

/-- A slot keeps the queue within the limit. -/
theorem advanceSlot (holds : QueueCapped state)
    (ok : advanceSlot config checks state = .ok after) : QueueCapped after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have first : QueueCapped run.cached := by rw [cachedEq]; exact holds
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · exact of_same (s := run.epoched) rfl (first.processEpoch epochedOk)
  · exact of_same (s := run.epoched) rfl (by rw [same]; exact first)

/-- Every upgrade keeps the queue within the limit.

Electra starts it empty, and later upgrades carry it. -/
theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : QueueCapped pre.state) (ok : upgradeNext config checks pre = .ok post) :
    QueueCapped post.val.state :=
  upgradeNext_pending (P := fun s => QueueCapped s)
    (fun _ before => fun electra => absurd electra (Nat.not_le_of_lt before))
    (fun t empty => by
      intro electra
      rw [← Array.length_toList, empty electra]
      exact Nat.zero_le _)
    (fun {_ _ s t} electra later _ _ _ queue _ holds => by
      intro _
      rw [← Array.length_toList, queue, Array.length_toList]
      exact holds electra)
    holds ok (.inl fun s t upgraded holds => by
      -- The filter keeps the queue, so it keeps its length.
      obtain ⟨g, queue, -⟩ := upgradeToIzar_queue upgraded
      intro _
      have := holds (by decide)
      have same : (t.pendingConsolidations (by decide)).data.size =
          (s.pendingConsolidations (by decide)).data.size := by
        rw [queue, Array.size_map]
      rw [same]
      exact this)

end QueueCapped

end EthLib.Consensus
