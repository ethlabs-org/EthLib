import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee

/-!
# From PQ the sync committee is drawn from the attesting set

This is the control for the sync draw of the PQ-FORK section "Fork-aware draw contracts".

It is written for pq-orbit-swarm task 358.

Its states are on the mainnet preset, at Heze or at PQ, with draws queried for epoch 5.

Their one validator is active and unslashed.

It is at the Electra cap, or at the Izar cap for the PQ witness `pqV`.

Every stored attesting set of theirs is the empty set of epoch 5.

- `sync_pq_empty`: at PQ the candidates are the empty attesting set.
  So the draw throws `noCandidates`.
  At Heze the same registry draws, through `SyncDrawEnds.of_atCap`.
- `old_atCap_false`: so `SyncDrawEnds.of_atCap` needs a witness in the attesting set.
  Plain activity is not enough, even for a validator at the PQ cap.
- `old_of_eq_false`: so `SyncDrawEnds.of_eq` needs the two forks on the same side of PQ.
-/

namespace EthLib.Consensus.DrawSyncControl

open Base

/-- A tactic that fills a field of a state with an empty or zero value. -/
macro "fill0" : tactic => `(tactic| first
    | exact default
    | exact .ofVector (Vector.replicate _ default)
    | exact ⟨Vector.replicate _ default⟩
    | exact Vector.replicate _ default
    | exact ⟨#[], by simp⟩
    | exact ⟨#[], fun _ => by simp⟩
    | exact .ofData #[] fun _ => by simp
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
def activeAt (balance : Gwei) : Validator where
  pubkey := ⟨Vector.replicate 48 7⟩
  withdrawalCredentials := Vector.replicate 32 2
  effectiveBalance := balance
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := 0
  exitEpoch := FAR_FUTURE_EPOCH
  withdrawableEpoch := FAR_FUTURE_EPOCH
  xmssPubkey := Validator.zeroKey
  vrfRoot := Validator.zeroKey

/-- A mainnet state with the registry `registry`, whose stored attesting sets are all empty at 5. -/
noncomputable def drawState (fork : Fork) (late : .glamsterdam ≤ fork)
    (registry : Array Validator) : BeaconState Preset.mainnet fork :=
  { anyState Preset.mainnet fork late with
    validators := .ofData registry fun before =>
      absurd (Nat.lt_of_lt_of_le before late) (Nat.lt_irrefl _)
    attestingSets := fun _ => Vector.replicate _ (AttestingSet.empty 5) }

/-- The validator at the Electra cap. -/
def electraV : Validator := activeAt Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA

/-- The validator at the PQ cap of the draws, `MAX_EFFECTIVE_BALANCE_IZAR`.

From spec c49bb00df to the two-step model the PQ cap was the Electra cap, 2,048 ETH.

At spec 1880af939 the weighted draw compares against `MAX_EFFECTIVE_BALANCE_IZAR`, 8,192 ETH.

That is izar/beacon-chain.md:1407 (EIP8561), with the value at izar/beacon-chain.md:488. -/
def pqV : Validator := activeAt Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR

/-- The PQ state with `electraV`. -/
noncomputable abbrev pqState := drawState .pq (by decide) #[electraV]

/-- The Heze state with `electraV`. -/
noncomputable abbrev hezeState := drawState .hegota (by decide) #[electraV]

/-- At PQ the candidates of epoch 5 are the empty attesting set, whatever the registry. -/
theorem pq_candidates (registry : Array Validator) :
    getActiveValidatorIndices (drawState .pq (by decide) registry) 5 = [] := by
  have held : getAttestingSet (drawState .pq (by decide) registry) (by decide) 5 =
      .ok (AttestingSet.empty 5) :=
    rfl
  unfold getActiveValidatorIndices
  rw [dite_eq_left (by decide), held]
  simp [AttestingSet.members, AttestingSet.empty]

/-- At PQ the draw of epoch 5 throws `noCandidates`, whatever the registry and the seed. -/
theorem pq_draw_fails (registry : Array Validator) (seed : Bytes32) :
    computeBalanceWeightedSelection (drawState .pq (by decide) registry)
      (getActiveValidatorIndices (drawState .pq (by decide) registry) 5).toArray seed
      Preset.mainnet.SYNC_COMMITTEE_SIZE true = .error .noCandidates := by
  rw [pq_candidates]
  simp [computeBalanceWeightedSelection, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- At PQ the draw of epoch 5 does not end, whatever the registry. -/
theorem pq_not_ends (registry : Array Validator) :
    ¬ SyncDrawEnds (drawState .pq (by decide) registry) 5 := by
  obtain ⟨seed, seedOk⟩ := getSeed_ok (state := drawState .pq (by decide) registry) (epoch := 5)
    DOMAIN_SYNC_COMMITTEE (by decide) (by decide)
  intro ends
  obtain ⟨_, drawn⟩ := ends seed seedOk
  rw [pq_draw_fails] at drawn
  cases drawn

/-- At Heze the same registry draws: `electraV` is active and at the cap. -/
theorem heze_ends : SyncDrawEnds hezeState 5 := by
  have data : hezeState.validators.data = #[electraV] := rfl
  refine SyncDrawEnds.of_atCap (by unfold DrawFits; decide) ?_ (fun pq => absurd pq (by decide))
    (AttestingSetsInRange.of_lt (by decide) _) ⟨0, electraV, by simp [data], ?_, by decide⟩
    (by simp [data]) (by simp [data]; decide)
  · intro validator member
    simp [data] at member
    subst member
    decide
  · simp [isAttestingAtFork, isActiveValidator, electraV, activeAt, FAR_FUTURE_EPOCH]
    decide

/-- The current contract at PQ: the candidates are the empty attesting set, and the draw fails.

At Heze the same registry draws. -/
theorem sync_pq_empty :
    getActiveValidatorIndices pqState 5 = [] ∧
      (∀ seed, computeBalanceWeightedSelection pqState
        (getActiveValidatorIndices pqState 5).toArray seed Preset.mainnet.SYNC_COMMITTEE_SIZE true =
          .error .noCandidates) ∧
      ¬ SyncDrawEnds pqState 5 ∧ SyncDrawEnds hezeState 5 :=
  ⟨pq_candidates _, pq_draw_fails _, pq_not_ends _, heze_ends⟩

#print axioms sync_pq_empty

/-- `SyncDrawEnds.of_atCap` with a witness that is only active is false at PQ.

`pqV` is active, unslashed and at the PQ cap, and every other premise holds. -/
theorem old_atCap_false :
    ¬ ∀ (state : BeaconState Preset.mainnet .pq) (epoch : Epoch),
      DrawFits Preset.mainnet .pq →
      (∀ validator ∈ state.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap Preset.mainnet .pq) →
      (∃ validator ∈ state.validators.data, isActiveValidatorAtFork .pq validator epoch ∧
        validator.effectiveBalance.toNat = drawCap Preset.mainnet .pq) →
      state.validators.data.size ≤ 2 ^ 40 →
      Preset.mainnet.SYNC_COMMITTEE_SIZE.toNat * state.validators.data.size < 2 ^ 64 →
      SyncDrawEnds state epoch := by
  intro old
  have data : (drawState .pq (by decide) #[pqV]).validators.data = #[pqV] := rfl
  refine pq_not_ends #[pqV] (old _ 5 (by unfold DrawFits; decide) ?_
    ⟨pqV, by simp [data], by decide, by decide⟩ (by simp [data]) (by simp [data]; decide))
  intro validator member
  simp [data] at member
  subst member
  decide

#print axioms old_atCap_false

/-- `SyncDrawEnds.of_eq` from Heze to PQ, without the PQ premises, is false. -/
theorem old_of_eq_false :
    ¬ ∀ (state : BeaconState Preset.mainnet .hegota) (other : BeaconState Preset.mainnet .pq)
      (epoch : Epoch), other.validators.data = state.validators.data →
      other.randaoMixes.elements = state.randaoMixes.elements →
      (.pectra ≤ Fork.pq ↔ .pectra ≤ Fork.hegota) →
      SyncDrawEnds state epoch → SyncDrawEnds other epoch := by
  intro old
  exact pq_not_ends #[electraV] (old hezeState pqState 5 rfl rfl (by decide) heze_ends)

#print axioms old_of_eq_false

end EthLib.Consensus.DrawSyncControl
