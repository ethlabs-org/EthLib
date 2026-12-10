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
  EpochCharged.of_bound fun electra _ _ kept computed =>
    processEpoch_consolidation_charged electra kept computed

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
    (active : isActiveAtFork a e i = true) : isActiveAtFork b e i = true :=
  kept.transport (Run.split_ne_far epochCharged_epochConsolidationCharge pre genesis before step
    pqp pq suffix below).2.2 read held le guard active

/-- A2 under Q at the end of a run from a PQ anchor, whose run ceiling is below FAR.

The anchor keeps the invariant, so every state of the run keeps its attester records. -/
theorem NearExitKept.transport_of_pqRun {x : ForkedBeaconState preset} {fork : Base.Fork}
    {a b : BeaconState preset fork} (pq : .pq ≤ fork)
    (kept : NearExitKept (Nat.le_trans (by decide) pq) a b) (pqx : .pq ≤ x.fork)
    (holds : Invariant x.state) (run : Run config checks x ⟨fork, b⟩)
    (below : runCeiling (epochConsolidationCharge preset config) run.blocks x ⟨fork, b⟩ <
      FAR_FUTURE_EPOCH.toNat)
    {i : Nat} {v : Validator} (read : a.validators.data[i]? = some v)
    (held : AssignedEligible v) {e : Epoch} (le : e ≤ activityFixedEpoch a)
    (guard : (getCurrentEpoch b).toNat ≤ (activityFixedEpoch a).toNat + 1)
    (active : isActiveAtFork a e i = true) : isActiveAtFork b e i = true :=
  kept.transport (Run.earliestConsolidationEpoch_ne_far epochCharged_epochConsolidationCharge
    pqx holds pq run below).2 read held le guard active

end EthLib.Consensus
