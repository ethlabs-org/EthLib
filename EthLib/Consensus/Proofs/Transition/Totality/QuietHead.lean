module

public import EthLib.Consensus.Proofs.Transition.InactivityLeak
public import EthLib.Consensus.Proofs.Transition.Totality.Quiet
public import EthLib.Consensus.Proofs.Transition.Totality.Supply

/-!
# Proofs: from PQ, an epoch with no flag set pays no reward

A run of empty slots sets no participation flag from its third epoch on (`Quiet`).

From PQ the rewards stage then pays no reward at any position.

- A flag reward goes only to an unslashed participant, and no validator participates.
- The orbit scaling multiplies each delta, so a zero reward stays zero.
- The inactivity deltas hold only penalties.

So a successful prefix of its first three stages raises no such measure (`measure_le_of_head_quiet`).

The measure meets `DeltasRaise` and `ReadsSupply`, and the registry is within its limit.

Reading only those fields does not suffice: penalties can raise a measure that counts zero balances.

The supply and the potential of an epoch use that bound with no issuance and no orbit allowance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- Deltas applied in turn, with no reward at any position of the registry, raise no such measure.
-/
private theorem DeltasRaise.foldlM_applyAllDeltas_le_of_zero
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure) :
    ∀ {deltas : List RewardsAndPenalties} {state after : BeaconState preset fork},
      (∀ delta ∈ deltas, ∀ j < state.validators.data.size, delta.rewards.getD j 0 = 0) →
      deltas.foldlM applyAllDeltas state = .ok after → measure after ≤ measure state
  | [], state, after, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact Nat.le_refl _
  | delta :: rest, state, after, zero, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, step, folded⟩ := computed
    -- The first deltas add no reward, since each position of the registry has none.
    have first := raise.foldlM_applyDeltas_le step
    have none : ((List.range state.validators.data.size).map fun index =>
        (delta.rewards.getD index 0).toNat).sum = 0 := by
      refine List.sum_eq_zero fun x member => ?_
      obtain ⟨index, inside, rfl⟩ := List.mem_map.mp member
      rw [zero delta List.mem_cons_self index (List.mem_range.mp inside), UInt64.toNat_zero]
    -- The rest read the same registry size.
    have size := (sameSizes_applyAllDeltas step).1
    have others := DeltasRaise.foldlM_applyAllDeltas_le_of_zero raise
      (fun other member j inside => zero other (List.mem_cons_of_mem _ member) j (by omega)) folded
    omega

/-- From PQ, when no flag of either epoch is set, the rewards and penalties raise no such measure.

No validator participates, so no flag pays a reward, and the orbit scaling keeps that zero.

The inactivity deltas hold only penalties. -/
theorem processRewardsAndPenalties_measure_le_of_unset {measure : BeaconState preset fork → Nat}
    (raise : DeltasRaise measure) (pq : .pq ≤ fork) (indexable : state.RegistryIndexable)
    (previousUnset : ∀ flags ∈ (state.previousEpochParticipation
      (Nat.le_trans (by decide) pq)).data, flags = 0)
    (currentUnset : ∀ flags ∈ (state.currentEpochParticipation
      (Nat.le_trans (by decide) pq)).data, flags = 0)
    (computed : processRewardsAndPenalties config state = .ok after) :
    measure after ≤ measure state := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact Nat.le_refl _
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨raw, flagDeltas, ⟨inactivityRewards, inactivityPenalties⟩, flagged, scaled, -,
    penalized, applied⟩ := processRewardsAndPenalties_altair_steps altair genesis computed
  -- Each flag of the previous epoch has no participant, so no raw flag delta has a reward.
  have rawZero : ∀ delta ∈ raw, ∀ j < state.validators.data.size, delta.rewards.getD j 0 = 0 := by
    rintro ⟨rewards, penalties⟩ member j inside
    obtain ⟨flag, _, step⟩ := mapM_ok_mem flagged _ member
    obtain ⟨participating, _, _, _, listed, _, _, _, entries⟩ :=
      getFlagIndexDeltas_getD indexable step
    have empty := getUnslashedParticipatingIndices_eq_nil_of_unset altair previousUnset
      currentUnset listed
    obtain ⟨eligible, -, ineligible, counted⟩ := entries j inside
    cases eligible
    · exact (ineligible rfl).1
    · obtain ⟨_, -, -, absent⟩ := counted rfl
      exact (absent (by simp [empty])).1
  -- The orbit scaling keeps each zero reward at zero.
  have flagZero : ∀ delta ∈ flagDeltas, ∀ j < state.validators.data.size,
      delta.rewards.getD j 0 = 0 := by
    intro delta member j inside
    obtain ⟨source, sourceIn, step⟩ := mapM_ok_mem (scaled pq) _ member
    have entry := (scaleOrbitDeltas_getD step j).1
    rw [rawZero source sourceIn j inside, UInt64.toNat_zero, orbitScaleAt_zero] at entry
    exact UInt64.toNat_inj.mp (by rw [entry, UInt64.toNat_zero])
  refine DeltasRaise.foldlM_applyAllDeltas_le_of_zero raise (fun delta member j inside => ?_)
    applied
  rcases List.mem_append.mp member with flag | last
  · exact flagZero delta flag j inside
  · obtain rfl := List.mem_singleton.mp last
    exact getInactivityPenaltyDeltas_rewards penalized j

/-- From PQ, when no flag is set, the first three stages of an epoch raise no such measure.

The measure meets `DeltasRaise` and `ReadsSupply`, and the registry is within its limit.

The bound holds on a successful prefix of the three stages; it does not say that the epoch succeeds.
-/
theorem measure_le_of_head_quiet {measure : BeaconState preset fork → Nat}
    (raise : DeltasRaise measure) (reads : ReadsSupply measure) (pq : .pq ≤ fork)
    (within : state.RegistryWithinLimit) (quiet : Quiet state)
    (trace : EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  have justifiedEq : processJustificationAndFinalization state = .ok justified :=
    EpochStage.action_cases.mp justifiedOk
  have scoredEq := EpochStage.action_cases.mp scoredOk
  simp only [EpochStage.Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok after :=
    EpochStage.action_cases.mp rewardedOk
  -- Justification changes only the checkpoints and their bits, and the update only the scores.
  obtain ⟨-, -, -, -, -, validators1, -, -, previous1, current1⟩ :=
    processJustificationAndFinalization_keeps justifiedEq
  have kept1 : justified.balances = state.balances ∧
      justified.pendingDeposits = state.pendingDeposits := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact ⟨by rw [← rest], by rw [← rest]⟩
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have field {α : Type} (read : BeaconState preset fork → α)
      (same : ∀ scores, read { justified with inactivityScores := scores } = read justified) :
      read scored = read justified := by
    rw [scoredFrame]
    exact same _
  have validatorsS : scored.validators = state.validators :=
    (field _ fun _ => rfl).trans validators1
  have previousS : scored.previousEpochParticipation = state.previousEpochParticipation :=
    (field _ fun _ => rfl).trans previous1
  have currentS : scored.currentEpochParticipation = state.currentEpochParticipation :=
    (field _ fun _ => rfl).trans current1
  have indexableS : scored.RegistryIndexable := by
    have indexable := within.indexable
    unfold BeaconState.RegistryIndexable at indexable ⊢
    rw [validatorsS]
    exact indexable
  have raised := processRewardsAndPenalties_measure_le_of_unset raise pq indexableS
    (by rw [previousS]; exact quiet.2.2 altair) (by rw [currentS]; exact quiet.1.2 altair)
    rewardedEq
  have identical : measure scored = measure state :=
    reads validatorsS ((field _ fun _ => rfl).trans kept1.1)
      ((field _ fun _ => rfl).trans kept1.2)
  omega

end EthLib.Consensus
