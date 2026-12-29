module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.RegistryKept
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Consolidations that land within the withdrawal delay

From PQ, a consolidation queued after a state lands no earlier than the withdrawal delay after it.

`PinMoveLanding` and `PinInflowRun` read this.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace PinConsolidationQueue

/-- Each queued consolidation is in `L`, or its source has an assigned exit after the epoch `e`.
-/
def Inherited (L : List PendingConsolidation) (e : Epoch) {fork : Fork}
    (s : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ c ∈ (s.pendingConsolidations electra).data.toList, c ∈ L ∨
    ∃ w, s.validators.data[c.sourceIndex.toNat]? = some w ∧ e < w.exitEpoch ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH

/-- A step that keeps the assigned exits and only shrinks the queue keeps the property. -/
private theorem Inherited.of_subset {L : List PendingConsolidation} {e : Epoch} {fork : Fork}
    {s t : BeaconState preset fork} (holds : Inherited L e s) (life : RegistryLifecycle s t)
    (subset : ∀ electra : .pectra ≤ fork, ∀ c ∈ (t.pendingConsolidations electra).data.toList,
      c ∈ (s.pendingConsolidations electra).data.toList) :
    Inherited L e t := by
  intro electra c member
  rcases holds electra c (subset electra c member) with listed | ⟨v, found, later, assigned⟩
  · exact .inl listed
  · obtain ⟨w, read, kept⟩ := life.validators _ v found
    have exit := kept.exitEpoch assigned
    exact .inr ⟨w, read, by rw [exit]; exact later, by rw [exit]; exact assigned⟩

/-- A block appends sources that exit after its epoch, and keeps every assigned exit. -/
private theorem block {L : List PendingConsolidation} {e : Epoch} {fork : Fork}
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {body : BeaconBlock preset fork}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s body = .ok t) (holds : Inherited L e s)
    (epoch : e ≤ getCurrentEpoch s) : Inherited L e t := by
  have life := registryLifecycle_processBlock_atFork ok
  have appends := (ConsolidationQueueRise.appends_processBlock delay ok).2.2
  intro electra c member
  obtain ⟨added, queue, new⟩ := appends electra
  rw [queue] at member
  rcases List.mem_append.mp member with old | fresh
  · rcases holds electra c old with listed | ⟨v, found, later, assigned⟩
    · exact .inl listed
    · obtain ⟨w, read, kept⟩ := life.validators _ v found
      have exit := kept.exitEpoch assigned
      exact .inr ⟨w, read, by rw [exit]; exact later, by rw [exit]; exact assigned⟩
  · obtain ⟨w, read, later, assigned, -⟩ := new.1 c fresh
    exact .inr ⟨w, read, UInt64.lt_of_le_of_lt epoch later, assigned⟩

/-- An epoch stage drops at most a prefix of the queue and keeps every assigned exit. -/
private theorem stage {L : List PendingConsolidation} {e : Epoch} {fork : Fork}
    {k : EpochStage} {a b : BeaconState preset fork} (edge : EpochStage.Edge config checks k a b)
    (prior : Inherited L e a) : Inherited L e b := by
  have life := edge.registryKept.life
  by_cases electra : .pectra ≤ fork
  case neg => exact fun witness => absurd witness electra
  by_cases pass : k = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    obtain ⟨_, -, -, queue⟩ := processPendingConsolidations_pass edge
    refine prior.of_subset life fun witness c member => ?_
    rw [queue] at member
    exact (List.drop_sublist _ _).subset member
  · have same : b.pendingConsolidations = a.pendingConsolidations :=
      edge.samePendingQueue pass
    refine prior.of_subset life fun witness c member => ?_
    rw [same] at member
    exact member

/-- An epoch drops a prefix of the queue and keeps every assigned exit. -/
private theorem epoch {L : List PendingConsolidation} {e : Epoch} {fork : Fork}
    {s t : BeaconState preset fork} (ok : processEpoch config checks s = .ok t)
    (holds : Inherited L e s) : Inherited L e t :=
  (processEpoch_trace ok).transport (fun a b => Inherited L e a → Inherited L e b)
    (fun _ => id) (fun one two => two ∘ one)
    (fun _ _ _ _ computed => stage (EpochStage.action_cases.mp computed)) holds

/-- From PQ, a step keeps the property for an epoch no later than its input's. -/
private theorem step {L : List PendingConsolidation} {e : Epoch} {x y : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (step : Step config checks x y) (holds : Inherited L e x.state)
    (epoch : e ≤ getCurrentEpoch x.state) : Inherited L e y.state := by
  cases step with
  | block engine signed available ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact block delay blockRun.processedOk holds epoch
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    have first : Inherited L e run.cached := by rw [cachedEq]; exact holds
    have kept : Inherited L e run.epoched := by
      obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
      · exact PinConsolidationQueue.epoch epochedOk first
      · rw [same]; exact first
    exact kept

end PinConsolidationQueue

/-- From PQ, each consolidation queued at a run's end was queued at its start.

Otherwise its source exits after the start's epoch. -/
theorem Run.consolidationsInherited_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    PinConsolidationQueue.Inherited
      (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList
      (getCurrentEpoch x.state) y.state := by
  induction run with
  | nil =>
    intro _ c member
    exact .inl member
  | @snoc middle last pre step ih =>
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    exact PinConsolidationQueue.step middlePq delay step ih
      (currentEpoch_le_of_chainSteps pre.chainSteps)

/-- From PQ, a consolidation that can land within the withdrawal delay was queued at the start.

Its source can withdraw within the withdrawal delay of the run's start.

The run starts at a state reached from genesis.

A consolidation queued later has its source exit after the start's epoch.

That source withdraws no earlier than the delay after its exit. -/
theorem Run.consolidationsDue_subset_of_pq {g x y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g x)
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) (cutoff : Nat)
    (short : cutoff < (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∀ c ∈ (y.state.pendingConsolidations
      (Nat.le_trans (by decide : Fork.pectra ≤ Fork.pq)
        (Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)))).data.toList,
      ∀ v, y.state.validators.data[c.sourceIndex.toNat]? = some v →
        v.withdrawableEpoch.toNat ≤ cutoff →
          c ∈ (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList := by
  intro c member v found due
  have yPq := Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)
  rcases run.consolidationsInherited_of_pq pq delay _ c member with listed |
    ⟨w, read, later, _⟩
  · exact listed
  · rw [found, Option.some.injEq] at read
    subst read
    obtain ⟨-, sources⟩ := (history.append run).pendingConsolidation_invariant genesis
      (Nat.le_trans (by decide) yPq) delay (fun _ => delays)
    obtain ⟨v', found', -, waits, -⟩ := sources c member
    rw [found, Option.some.injEq] at found'
    subst found'
    have lt := UInt64.lt_iff_toNat_lt.mp later
    omega

end EthLib.Consensus
