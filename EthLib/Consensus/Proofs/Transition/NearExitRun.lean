module

public import EthLib.Consensus.Proofs.Transition.NearExitHandover
public import EthLib.Consensus.Proofs.Transition.ConsolidationSplit
public import EthLib.Consensus.Proofs.Transition.Totality.EpochExits

/-!
# Proofs: the end premise of A2 under Q, from the run ceiling

A2 under Q needs the end of the consolidation queue below `FAR_FUTURE_EPOCH` at its last state.

The epoch bound of the queue end and the run ceiling give it, while the ceiling stays below FAR.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Every epoch moves the end of the consolidation queue on by at most the epoch charge. -/
theorem epochCharged_epochConsolidationCharge :
    EpochCharged preset config checks (epochConsolidationCharge preset config) :=
  EpochCharged.of_bound fun electra _ _ computed =>
    processEpoch_consolidation_charged electra computed

/-- A2 under Q at the end of a run from genesis, split at its first PQ state.

The end premise comes from the run ceiling of the PQ part, when that ceiling is below FAR.

The validator must meet Q at the first state of the relation. -/
theorem NearExitKept.transport_of_split {g x p : ForkedBeaconState preset} {fork : Base.Fork}
    {a b : BeaconState preset fork} (pq : .pq ≤ fork)
    (kept : NearExitKept (Nat.le_trans (by decide) pq) a b)
    (pre : Run config checks g x) (genesis : Genesis config checks g) (before : x.fork < .pq)
    (step : Step config checks x p) (pqp : .pq ≤ p.fork)
    (suffix : Run config checks p ⟨fork, b⟩)
    (below : runCeiling (epochConsolidationCharge preset config) suffix.blocks x ⟨fork, b⟩ <
      FAR_FUTURE_EPOCH.toNat)
    {i : Nat} {v : Validator} (read : a.validators.data[i]? = some v)
    (held : AssignedEligible v) {e : Epoch} (le : e ≤ activityFixedEpoch a)
    (guard : (getCurrentEpoch b).toNat ≤ (activityFixedEpoch a).toNat + 1)
    (active : isActiveAtFork a e i = true) :
    isActiveAtFork b e i = true ∨
      (PqDeposits.replaced v = true ∧ v.activationEligibilityEpoch < getCurrentEpoch b) :=
  kept.transport (Run.split_ne_far epochCharged_epochConsolidationCharge pre genesis before step
    pqp pq suffix below).2.2 read held le guard active

/-- The handover clause under Q at the end of a run from genesis, split at its first PQ state. -/
theorem NearExitKept.handover_of_split {g x p : ForkedBeaconState preset} {fork : Base.Fork}
    {a b : BeaconState preset fork} (pq : .pq ≤ fork)
    (kept : NearExitKept (Nat.le_trans (by decide) pq) a b)
    (pre : Run config checks g x) (genesis : Genesis config checks g) (before : x.fork < .pq)
    (step : Step config checks x p) (pqp : .pq ≤ p.fork)
    (suffix : Run config checks p ⟨fork, b⟩)
    (below : runCeiling (epochConsolidationCharge preset config) suffix.blocks x ⟨fork, b⟩ <
      FAR_FUTURE_EPOCH.toNat)
    {i : Nat} {v w : Validator} (read : a.validators.data[i]? = some v)
    (later : b.validators.data[i]? = some w) (held : AssignedEligible v)
    (replacedLast : PqDeposits.replaced w = true)
    (low : w.activationEligibilityEpoch ≤ activityFixedEpoch a) :
    PqDeposits.replaced v = true ∧ w.activationEligibilityEpoch = v.activationEligibilityEpoch :=
  kept.handover (Run.split_ne_far epochCharged_epochConsolidationCharge pre genesis before step
    pqp pq suffix below).2.2 read later held replacedLast low

/-- A2 under Q at the end of a run from a PQ anchor, whose run ceiling is below FAR. -/
theorem NearExitKept.transport_of_pqRun {x : ForkedBeaconState preset} {fork : Base.Fork}
    {a b : BeaconState preset fork} (pq : .pq ≤ fork)
    (kept : NearExitKept (Nat.le_trans (by decide) pq) a b) (pqx : .pq ≤ x.fork)
    (run : Run config checks x ⟨fork, b⟩)
    (below : runCeiling (epochConsolidationCharge preset config) run.blocks x ⟨fork, b⟩ <
      FAR_FUTURE_EPOCH.toNat)
    {i : Nat} {v : Validator} (read : a.validators.data[i]? = some v)
    (held : AssignedEligible v) {e : Epoch} (le : e ≤ activityFixedEpoch a)
    (guard : (getCurrentEpoch b).toNat ≤ (activityFixedEpoch a).toNat + 1)
    (active : isActiveAtFork a e i = true) :
    isActiveAtFork b e i = true ∨
      (PqDeposits.replaced v = true ∧ v.activationEligibilityEpoch < getCurrentEpoch b) :=
  kept.transport (Run.earliestConsolidationEpoch_ne_far epochCharged_epochConsolidationCharge
    pqx pq run below).2 read held le guard active

end EthLib.Consensus
