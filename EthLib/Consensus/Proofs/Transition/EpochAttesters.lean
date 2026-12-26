module

public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# The attesters of a vote through the following epoch

The run preserves the active indices and shuffle seed of the vote's epoch.
-/

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A run from the vote's epoch through at most the next one keeps its attesters. -/
public theorem Run.getAttestingIndices_eq_of_recent {first last : BeaconState preset fork}
    -- The run stays on one fork.
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The buffer of RANDAO mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From PQ, no epoch transition of the run writes over the attesting set of the vote's epoch.
    (ring : .pq ≤ fork → RingApart first last (getCurrentEpoch first))
    -- The vote belongs to the starting epoch.
    {a : Attestation preset fork} (inside : computeEpochAtSlot preset a.data.slot =
      getCurrentEpoch first)
    -- The run ends in that epoch or the following one.
    (recent : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch first).toNat + 1) :
    -- Both states read the same attesters.
    getAttestingIndices last a = getAttestingIndices first a :=
  (runKept_of_chainSteps run.chainSteps).getAttestingIndices_eq
    (by rw [inside]; exact Nat.le_add_right _ _)
    (inside ▸ getCurrentEpoch_le_activityFixedEpoch first)
    -- Neither epoch writes the position that the seed of the starting epoch reads.
    (by rw [inside]; omega) (fun pq => inside ▸ ring pq)

/-- The endpoints of a run within one epoch agree on the attesters of a vote of that epoch. -/
public theorem Run.getAttestingIndices_eq_of_same_epoch {first last : BeaconState preset fork}
    -- The run starts at `first` and ends at `last`.
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The buffer of RANDAO mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run stays within one epoch.
    (same : getCurrentEpoch last = getCurrentEpoch first)
    -- The slot of the vote lies in that epoch.
    {a : Attestation preset fork} (inside : computeEpochAtSlot preset a.data.slot =
      getCurrentEpoch first) :
    -- The attesters read at the end are those read at the start.
    getAttestingIndices last a = getAttestingIndices first a :=
  -- A run within one epoch has no epoch transition, so it writes over no attesting set.
  run.getAttestingIndices_eq_of_recent apart
    (fun _ _ low high => absurd (same ▸ high) (UInt64.not_lt.mpr low)) inside
    (by rw [same]; exact Nat.le_succ _)

end EthLib.Consensus
