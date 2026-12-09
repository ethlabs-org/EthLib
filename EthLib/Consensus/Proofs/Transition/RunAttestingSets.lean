module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
public import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
public import EthLib.Consensus.Proofs.UpgradeAttestingSets

/-!
# Proofs: a run keeps its attesting sets well formed

Before PQ no set is read.

The upgrade to PQ writes well formed sets.

From PQ only the attesting set update writes a set, and it writes a well formed one.

Every other step keeps each read of a set, grows the registry and keeps the current epoch from
falling.

It also keeps activity up to `MAX_SEED_LOOKAHEAD` epochs ahead, and every set with a member is at
most `MIN_SEED_LOOKAHEAD + 1` epochs ahead.

So each member stays active at the epoch of its set when `MIN_SEED_LOOKAHEAD < MAX_SEED_LOOKAHEAD`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A step that keeps every set read keeps the sets well formed, given three facts.

It grows the registry, does not lower the current epoch, and keeps activity up to the fixed
epoch. -/
theorem AttestingSetsWellFormed.of_kept
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {state after : BeaconState preset fork} (sets : SetsKept state after)
    (grows : state.validators.data.size ≤ after.validators.data.size)
    (later : getCurrentEpoch state ≤ getCurrentEpoch after)
    (kept : ActiveKept (activityFixedEpoch state) state after)
    (wellFormed : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  have reads := sets.getAttestingSet_eq
  refine ⟨fun pq epoch attestingSet readOk => ?_, fun pq epoch attestingSet readOk => ?_,
    fun pq epoch attestingSet readOk => ?_, ?_⟩
  · rw [reads] at readOk
    exact wellFormed.nodup pq epoch attestingSet readOk
  · rw [reads] at readOk
    intro index member
    exact Nat.lt_of_lt_of_le (wellFormed.inRange pq epoch attestingSet readOk index member) grows
  · rw [reads] at readOk
    intro index member validator found
    -- The set is at most `MIN_SEED_LOOKAHEAD + 1` epochs ahead, inside the fixed epoch.
    have nonempty : attestingSet.members ≠ [] := List.ne_nil_of_mem member
    have window := wellFormed.tagged.read_le readOk nonempty
    have inside : epoch ≤ activityFixedEpoch state := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      have := epoch.toNat_lt
      omega
    obtain ⟨old, oldFound, oldActive⟩ : ∃ old, state.validators.data[index.toNat]? = some old ∧
        isActiveValidator old epoch = true := by
      have position := wellFormed.inRange pq epoch attestingSet readOk index member
      refine ⟨_, Array.getElem?_eq_getElem position, ?_⟩
      exact wellFormed.active pq epoch attestingSet readOk index member _
        (Array.getElem?_eq_getElem position)
    have same := kept epoch inside index.toNat
    simp only [isActiveAt, found, oldFound, Option.map_some, Option.getD_some, oldActive] at same
    exact same
  · have later' := UInt64.le_iff_toNat_le.mp later
    exact AttestingSetsTagged.of_kept sets.1 sets.2 later' wellFormed.tagged

/-- From PQ, an epoch keeps the attesting sets well formed.

The stages before the update keep every set read, the update writes a well formed set, and the
stages after keep every set read again. -/
theorem AttestingSetsWellFormed.of_processEpoch
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (wellFormed : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  -- The stages before the update.
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have headKeeps := stepKeeps_epochTrace altair head
  have atUpdate := wellFormed.of_kept lookahead headSets headKeeps.1
    (UInt64.le_of_eq (by simp only [getCurrentEpoch, headKeeps.2.1])) headKeeps.2.2
  -- The update writes a well formed set.
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have written : AttestingSetsWellFormed next :=
    ⟨.of_processAttestingSetUpdate edge atUpdate.nodup,
      .of_processAttestingSetUpdate edge atUpdate.inRange,
      .of_processAttestingSetUpdate edge atUpdate.active,
      .of_processAttestingSetUpdate edge atUpdate.tagged⟩
  -- The stages after the update.
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have tailKeeps := stepKeeps_epochTrace altair tail
  exact written.of_kept lookahead tailSets tailKeeps.1
    (UInt64.le_of_eq (by simp only [getCurrentEpoch, tailKeeps.2.1])) tailKeeps.2.2

/-- From PQ, a slot keeps the attesting sets well formed. -/
theorem AttestingSetsWellFormed.of_advanceSlot
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (wellFormed : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  -- Caching the slot writes roots, the header and the availability bits.
  have cached : AttestingSetsWellFormed run.cached :=
    wellFormed.of_kept lookahead (by rw [cachedEq]; exact .of_eq)
      (by rw [cachedEq]; exact Nat.le_refl _)
      (UInt64.le_of_eq (by simp only [getCurrentEpoch, cachedEq]))
      (ActiveKept.of_validators (by rw [cachedEq]) _)
  -- The epoch, when it runs, keeps the slot.
  have epoched : AttestingSetsWellFormed run.epoched ∧ run.epoched.slot = run.cached.slot := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · have keeps := stepKeeps_epochTrace (Nat.le_trans (by decide) pq)
        (processEpoch_trace epochedOk)
      exact ⟨cached.of_processEpoch lookahead pq epochedOk, keeps.2.1⟩
    · exact ⟨same ▸ cached, by rw [same]⟩
  -- The slot moves on by one, which does not lower the current epoch.
  refine epoched.1.of_kept (state := run.epoched) (after := run.result) lookahead .of_eq
    (Nat.le_refl _) ?_ (ActiveKept.of_validators rfl _)
  apply UInt64.le_iff_toNat_le.mpr
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  have next := run.next_toNat
  have slot : run.cached.slot = state.slot := by rw [cachedEq]
  show run.epoched.slot.toNat / _ ≤ run.next.toNat / _
  rw [epoched.2, slot, next]
  exact Nat.div_le_div_right (Nat.le_succ _)

end EthLib.Consensus
