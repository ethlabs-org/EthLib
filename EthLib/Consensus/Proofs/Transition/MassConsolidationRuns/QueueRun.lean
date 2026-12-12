module

public import EthLib.Consensus.Proofs.Transition.MassConsolidationRuns.QueueSlot
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# The consolidation queue and the registrations along a run, from Heze until PQ

See heze/beacon-chain.md:610–690 and 725–792 at d6491af02.

Queue proves `QueueHolds` over EL and PQ requests and parent payloads.

Here every step of a run keeps it: each block with its parent payload, and each slot with its epoch.

So a run between Heze states keeps the queue facts, when the withdrawal delay is positive.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The queue facts of a state, if its fork is from Heze until PQ. -/
def QueueHoldsAt (x : ForkedBeaconState preset) : Prop :=
  ∀ heze : .hegota ≤ x.fork ∧ x.fork < .pq, QueueHolds x.state heze

/-- No upgrade starts from Heze or later and ends before PQ, since PQ follows Heze. -/
private theorem not_upgrade_within {a b : Fork} (late : .hegota ≤ a) (up : a < b)
    (before : b < .pq) : False := by
  have low : Fork.hegota.ctorIdx ≤ a.ctorIdx := late
  have mid : a.ctorIdx < b.ctorIdx := up
  have high : b.ctorIdx < Fork.pq.ctorIdx := before
  have next : Fork.pq.ctorIdx = Fork.hegota.ctorIdx + 1 := rfl
  omega

/-- A slot from Heze keeps the queue facts, with the upgrades due after it.

An upgrade from Heze reaches PQ, where the facts claim nothing. -/
theorem queueHoldsAt_advanceSlotAcross {x y : ForkedBeaconState preset}
    (late : .hegota ≤ x.fork) (ok : advanceSlotAcross config checks x = .ok y)
    (holds : QueueHoldsAt x) : QueueHoldsAt y := by
  obtain ⟨advanced, slot, upgrades⟩ := bind_ok_iff.mp ok
  refine (processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
    (property := fun z => .hegota ≤ z.fork ∧ QueueHoldsAt z)
    (fun {_ post} held _ =>
      ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt held.1 post.property),
        fun heze => (not_upgrade_within held.1 post.property heze.2).elim⟩)
    ⟨late, fun heze => queueHolds_advanceSlot slot (holds heze)⟩ upgrades).2

/-- A step of a run from Heze keeps the queue facts, when the withdrawal delay is positive. -/
theorem Step.queueHoldsAt (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {x y : ForkedBeaconState preset} (step : Step config checks x y) (late : .hegota ≤ x.fork)
    (holds : QueueHoldsAt x) : QueueHoldsAt y := by
  cases step with
  | slot ok => exact queueHoldsAt_advanceSlotAcross late ok holds
  | block _ _ _ ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact fun heze => queueHolds_processBlock delay blockRun.processedOk (holds heze)

/-- A run from Heze keeps the queue facts, when the withdrawal delay is positive. -/
theorem Run.queueHoldsAt (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {x : ForkedBeaconState preset} (late : .hegota ≤ x.fork) (holds : QueueHoldsAt x) :
    ∀ {y : ForkedBeaconState preset}, Run config checks x y → QueueHoldsAt y
  | _, .nil => holds
  | _, .snoc pre step => Step.queueHoldsAt delay step
      (Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps))
      (Run.queueHoldsAt delay late holds pre)

/-- A run between Heze states keeps the queue facts, when the withdrawal delay is positive.

A pending source then still holds no registration, and a pending target only a self-registration.
-/
theorem Run.queueHolds (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {first last : BeaconState preset .hegota}
    (run : Run config checks ⟨.hegota, first⟩ ⟨.hegota, last⟩)
    (holds : QueueHolds first (by decide)) : QueueHolds last (by decide) :=
  Run.queueHoldsAt delay (x := ⟨.hegota, first⟩) (Nat.le_refl _) (fun _ => holds) run
    (by decide : Fork.hegota ≤ Fork.hegota ∧ Fork.hegota < Fork.pq)

/-- A run after the upgrade to Heze keeps the queue facts.

It needs every pending source of Gloas exiting, and the withdrawal delay positive. -/
theorem Run.queueHolds_of_upgradeToHeze
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {pre : BeaconState preset .glamsterdam} {post last : BeaconState preset .hegota}
    (ok : upgradeToHeze config pre = .ok post)
    (exiting : ∀ p ∈ (pre.pendingConsolidations (by decide)).data, ∃ v,
      pre.validators.data[p.sourceIndex.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (run : Run config checks ⟨.hegota, post⟩ ⟨.hegota, last⟩) : QueueHolds last (by decide) :=
  Run.queueHolds delay run (queueHolds_upgradeToHeze ok exiting)

end EthLib.Consensus.MassConsolidation.Ranked
