module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Queue

/-!
# Every pending consolidation source is exiting, before PQ

From a state whose consolidation queue is empty, a run before PQ queues only exiting sources.

The upgrades to Fulu, Gloas and Heze copy the queue and the registry.

So a run that crosses into Heze reaches a state whose pending sources are exiting.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A state whose queue is empty from Electra has a sound queue. -/
private theorem pendingConsolidationsSound_of_empty {fork : Fork} {s : BeaconState preset fork}
    (empty : ∀ electra : .pectra ≤ fork, (s.pendingConsolidations electra).data = #[]) :
    PendingConsolidationsSound config s :=
  ⟨⟨fun electra => by simp [empty electra],
    fun electra => by simp [PendingWithdrawOrdered, empty electra]⟩,
    fun electra => by simp [empty electra]⟩

/-- A run before PQ keeps the queue sound, when the withdrawal delay is positive.

No step reaches PQ, so no upgrade on the way needs the premises of the PQ upgrade. -/
private theorem pendingConsolidationsSound_of_run {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (first : PendingConsolidationsSound config g.state)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (before : x.fork < .pq) :
    PendingConsolidationsSound config x.state := by
  induction run with
  | nil => exact first
  | snoc pre step ih =>
    have held := ih (Nat.lt_of_le_of_lt step.chainStep.fork_le before)
    cases step with
    | slot ok =>
      -- A slot advances the state, then runs the upgrades due, none of them to PQ.
      obtain ⟨advanced, slotOk, upgraded⟩ := bind_ok_iff.mp ok
      exact (held.advanceSlot slotOk).processUpgrades (forked := ⟨_, advanced⟩)
        (fun _ pq => absurd before (Nat.not_lt_of_ge pq))
        (fun _ pq => absurd before (Nat.not_lt_of_ge pq)) upgraded
    | block engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      exact held.processBlock delay run.processedOk

/-- From a state whose queue is empty from Electra, each pending source along a run is exiting.

The run ends before PQ, and the withdrawal delay is positive.

A start before Electra, genesis included, has no queue, so its premise holds by itself. -/
theorem pendingSources_exiting_of_run {g x : ForkedBeaconState preset}
    (run : Run config checks g x)
    (empty : ∀ electra : .pectra ≤ g.fork, (g.state.pendingConsolidations electra).data = #[])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (before : x.fork < .pq) :
    ∀ electra : .pectra ≤ x.fork, ∀ p ∈ (x.state.pendingConsolidations electra).data,
      ∃ v, x.state.validators.data[p.sourceIndex.toNat]? = some v ∧
        v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  intro electra p member
  have sound := pendingConsolidationsSound_of_run run
    (pendingConsolidationsSound_of_empty empty) delay before
  obtain ⟨v, found, -, -, exiting⟩ := (sound.invariant electra).2 p (by simpa using member)
  exact ⟨v, found, exiting⟩

/-- On a run from an empty queue that crosses into Heze, each pending source is exiting.

It is the exiting premise of the queue facts, and the withdrawal delay is positive. -/
theorem sourcesExiting_of_run {g : ForkedBeaconState preset} {x : BeaconState preset .hegota}
    (run : Run config checks g ⟨.hegota, x⟩)
    (empty : ∀ electra : .pectra ≤ g.fork, (g.state.pendingConsolidations electra).data = #[])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    SourcesExiting x (by decide) :=
  pendingSources_exiting_of_run run empty delay (show Fork.hegota < .pq by decide)
    (show Fork.pectra ≤ .hegota by decide)

/-- A successful upgrade to Heze of the Gloas state that such a run ends at gives `QueueHolds`.

Inside a run the upgrade happens within a slot; `sourcesExiting_of_run` covers that case. -/
theorem queueHolds_upgradeToHeze_of_run {g : ForkedBeaconState preset}
    {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota}
    (run : Run config checks g ⟨.glamsterdam, pre⟩)
    (empty : ∀ electra : .pectra ≤ g.fork, (g.state.pendingConsolidations electra).data = #[])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : upgradeToHeze config pre = .ok post) : QueueHolds post (by decide) :=
  queueHolds_upgradeToHeze ok
    (pendingSources_exiting_of_run run empty delay (show Fork.glamsterdam < .pq by decide)
      (show Fork.pectra ≤ .glamsterdam by decide))

end EthLib.Consensus.MassConsolidation.Ranked
