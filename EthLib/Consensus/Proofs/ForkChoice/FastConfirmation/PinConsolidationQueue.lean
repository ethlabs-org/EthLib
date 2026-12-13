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

The headline does not read these results today.

They justify `pinDueLanded`, and pq-orbit-swarm task 333 is their intended consumer.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace PinConsolidationQueue

/-- Each queued consolidation is in `L`, or its source has an assigned exit after the epoch `e`.
-/
private def Inherited (L : List PendingConsolidation) (e : Epoch) {fork : Fork}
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
  · obtain ⟨w, read, later, assigned⟩ := new c fresh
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
      obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
      · exact PinConsolidationQueue.epoch epochedOk first
      · rw [same]; exact first
    exact kept

end PinConsolidationQueue

/-- From PQ, each consolidation queued at a run's end was queued at its start.

Otherwise its source exits after the start's epoch. -/
private theorem Run.consolidationsInherited_of_pq {x y : ForkedBeaconState preset}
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


namespace PinConsolidationQueue

/-- The stages of an epoch before the pending consolidations keep the property and the invariant.
-/
private theorem before_pass {L : List PendingConsolidation} {e : Epoch} {fork : Fork}
    {c t : BeaconState preset fork} (run : EpochPaymentsRun config checks c t)
    (holds : Inherited L e c) (invariant : PendingConsolidationInvariant config c) :
    Inherited L e run.deposited ∧ PendingConsolidationInvariant config run.deposited ∧
      run.deposited.slot = c.slot := by
  have e1 := EpochStage.action_cases.mp run.justifiedOk
  have e2 := EpochStage.action_cases.mp run.scoredOk
  have e3 := EpochStage.action_cases.mp run.rewardedOk
  have e4 := EpochStage.action_cases.mp run.registeredOk
  have e5 := EpochStage.action_cases.mp run.slashedOk
  have e6 := EpochStage.action_cases.mp run.resetOk
  have e7 := EpochStage.action_cases.mp run.depositedOk
  refine ⟨stage e7 (stage e6 (stage e5 (stage e4 (stage e3 (stage e2 (stage e1 holds)))))),
    e7.pendingConsolidationInvariant (e6.pendingConsolidationInvariant
      (e5.pendingConsolidationInvariant (e4.pendingConsolidationInvariant
        (e3.pendingConsolidationInvariant (e2.pendingConsolidationInvariant
          (e1.pendingConsolidationInvariant invariant)))))), ?_⟩
  exact e7.slot_eq.trans (e6.slot_eq.trans (e5.slot_eq.trans (e4.slot_eq.trans (e3.slot_eq.trans
    (e2.slot_eq.trans e1.slot_eq)))))

end PinConsolidationQueue

/-- From PQ, a consolidation that an epoch inside the withdrawal delay can land was queued at start.

The epoch runs on a state `c` that holds the registry and the queue of a state `s` of the run.

The pass of pending consolidations lands only an entry whose source is unslashed.

That source can withdraw by the next epoch. -/
theorem Run.consolidationLanded_of_pq {g x s : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g x)
    (run : Run config checks x s) (pq : .pq ≤ x.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) (cutoff : Nat)
    (short : cutoff < (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {c t : BeaconState preset s.fork} (validators : c.validators = s.state.validators)
    (queue : c.pendingConsolidations = s.state.pendingConsolidations) (slot : c.slot = s.state.slot)
    (within : (getCurrentEpoch s.state).toNat + 1 ≤ cutoff)
    (epochRun : EpochPaymentsRun config checks c t) :
    ∀ p ∈ (epochRun.deposited.pendingConsolidations
      (Nat.le_trans (by decide : Fork.pectra ≤ Fork.pq)
        (Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)))).data.toList,
      ∀ v, epochRun.deposited.validators.data[p.sourceIndex.toNat]? = some v →
        v.withdrawableEpoch ≤ getCurrentEpoch epochRun.deposited + 1 →
          p ∈ (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList := by
  intro p member v found due
  have sPq := Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)
  have holdsS := run.consolidationsInherited_of_pq pq delay
  have holdsC : PinConsolidationQueue.Inherited
      (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList
      (getCurrentEpoch x.state) c := by
    intro electra q mem
    rw [queue] at mem
    rcases holdsS electra q mem with listed | ⟨w, read, later, assigned⟩
    · exact .inl listed
    · exact .inr ⟨w, by rw [validators]; exact read, later, assigned⟩
  have invariantC : PendingConsolidationInvariant config c := by
    intro electra
    obtain ⟨nodup, sources⟩ := (history.append run).pendingConsolidation_invariant genesis
      electra delay (fun _ => delays)
    refine ⟨by rw [queue]; exact nodup, fun q mem => ?_⟩
    rw [queue] at mem
    obtain ⟨w, read, active, waits, assigned⟩ := sources q mem
    refine ⟨w, by rw [validators]; exact read, ?_, waits, assigned⟩
    have epochEq : getCurrentEpoch c = getCurrentEpoch s.state := by
      simp only [getCurrentEpoch, slot]
    rw [epochEq]
    exact active
  obtain ⟨inherited, invariant, slotP⟩ :=
    PinConsolidationQueue.before_pass epochRun holdsC invariantC
  have epochP : getCurrentEpoch epochRun.deposited = getCurrentEpoch s.state := by
    simp only [getCurrentEpoch, slotP, slot]
  rcases inherited _ p member with listed | ⟨w, read, later, _⟩
  · exact listed
  · rw [found, Option.some.injEq] at read
    subst read
    obtain ⟨-, sources⟩ := invariant (Nat.le_trans (by decide) sPq)
    obtain ⟨v', found', -, waits, -⟩ := sources p member
    rw [found, Option.some.injEq] at found'
    subst found'
    have lt := UInt64.lt_iff_toNat_lt.mp later
    have le := UInt64.le_iff_toNat_le.mp due
    rw [epochP] at le
    have next : (getCurrentEpoch s.state + 1).toNat ≤ (getCurrentEpoch s.state).toNat + 1 := by
      have one : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, one]; omega
    omega

end EthLib.Consensus
