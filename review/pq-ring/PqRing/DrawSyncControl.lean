import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee

/-!
# The sync committee draw before Izar

This is the control for the sync draw of the PQ-FORK section "Fork-aware draw contracts".

It is written for pq-orbit-swarm task 358.

Its state is on the mainnet preset, at Heze, with the draw queried for epoch 5.

Its one validator is active, unslashed and at the Electra cap.

- `heze_ends`: at Heze the sync draw ends, through `SyncDrawEnds.of_atCap`.

The helpers `anyState`, `drawState`, `activeAt` and `electraV` serve the other draw controls too.
-/

namespace EthLib.Consensus.DrawSyncControl

open Base

/-- A tactic that fills a field of a state with an empty or zero value. -/
macro "fill0" : tactic => `(tactic| first
    | exact default
    | exact .ofVector (Vector.replicate _ default)
    | exact ⟨Vector.replicate _ default⟩
    | exact Vector.replicate _ default
    -- The empty list is within the limit of every fork, if there is one.
    | exact ⟨#[], Serialization.Ssz.withinBound_zero _⟩
    | exact .ofData #[] (Serialization.Ssz.withinBound_zero _)
    | exact ⟨#[], by simp⟩
    | exact ⟨#[]⟩
    | exact .ofVector (Vector.replicate _ ⟨default, ⟨default, default, default⟩, default⟩)
    | exact fun h => absurd h.2 (by decide)
    | exact Serialization.Ssz.Rooted.of (by
        constructor <;> first
          | exact default | exact Vector.replicate _ default | exact ⟨Vector.replicate _ default⟩))

/-- `fill0`, or `fill0` on each field of a structure. -/
macro "fill1" : tactic => `(tactic| first | fill0 | (constructor <;> fill0))

/-- `fill1`, or `fill1` on each field of a structure. -/
macro "fill2" : tactic => `(tactic| first | fill1 | (constructor <;> fill1))

/-- A state at a fork from Gloas with every field empty or zero. -/
noncomputable def anyState (preset : Preset) (fork : Fork) (late : .glamsterdam ≤ fork) :
    BeaconState preset fork := by
  constructor <;> first
    | fill2
    | (intro; fill2)
    | exact fun h => absurd (Nat.lt_of_lt_of_le h.2 late) (Nat.lt_irrefl _)

/-- An active, unslashed validator with an effective balance `balance`. -/
def activeAt (balance : Gwei) : Validator :=
  { pubkey := ⟨Vector.replicate 48 7⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := balance
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := FAR_FUTURE_EPOCH
    withdrawableEpoch := FAR_FUTURE_EPOCH
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

/-- A mainnet state with the registry `registry`, whose stored attesting sets are all empty at 5. -/
noncomputable def drawState (fork : Fork) (late : .glamsterdam ≤ fork)
    (registry : Array Validator) : BeaconState Preset.mainnet fork :=
  { anyState Preset.mainnet fork late with
    -- From Gloas the registry has no limit.
    validators := .ofData registry (by
      simp [Serialization.Ssz.forkLimit, late, Serialization.Ssz.withinBound])
    attestingSets := fun _ => Vector.replicate _ (AttestingSet.empty 5) }

/-- The validator at the Electra cap. -/
def electraV : Validator := activeAt Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA

/-- The Heze state with `electraV`. -/
noncomputable abbrev hezeState := drawState .hegota (by decide) #[electraV]

/-- At Heze the sync draw ends: `electraV` is active and at the cap. -/
theorem heze_ends : SyncDrawEnds hezeState 5 := by
  have data : hezeState.validators.data = #[electraV] := rfl
  refine SyncDrawEnds.of_atCap (drawFits_presets _).1 ?_ (fun pq => absurd pq (by decide))
    (AttestingSetsInRange.of_lt (by decide) _) ⟨0, electraV, by simp [data], ?_, by decide⟩
    (by simp [data]) (by simp [data]; decide)
  · intro validator member
    simp [data] at member
    subst member
    decide
  · simp [isAttestingAtFork, isActiveValidator, electraV, activeAt, FAR_FUTURE_EPOCH]
    decide

/-! ## No sync draw from Izar

EIP-8390 removes the sync committee from Izar.

That is izar/beacon-chain.md:150 and 597-600 at spec 3c2f7efb5.

The model runs `processSyncCommitteeUpdates` only while `fork < .izar` (StateTransition.lean:148).

So no state at Izar or later draws a sync committee, and the PQ half of this control is retired.

It held `pq_candidates`, `pq_draw_fails`, `pq_not_ends` and `sync_pq_empty`.

It also held `old_atCap_false`, `old_of_eq_false`, the witness `pqV` and the state `pqState`.
-/

end EthLib.Consensus.DrawSyncControl
