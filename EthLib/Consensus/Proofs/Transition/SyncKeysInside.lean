module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ForkBoundary
-- The proofs use the private frame of the sync committees, and the keys of a new committee.
import all EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: a chain keeps the keys of the sync committees in the registry

A step from any state whose committees hold only keys of validators reaches another such state.

So a chain needs no start at genesis.

The registry never loses a key, and each new committee is drawn from it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From Altair and before Izar, each key of both sync committees is that of a validator. -/
def SyncKeysInside (state : BeaconState preset fork) : Prop :=
  ∀ during : .altair ≤ fork ∧ fork < .izar,
    (∀ key ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
      key ∈ validatorKeys state) ∧
    ∀ key ∈ (state.nextSyncCommittee during).value.pubkeys.toList, key ∈ validatorKeys state

/-- A step that keeps both committees and each validator key keeps the property. -/
theorem SyncKeysInside.of_kept (inside : SyncKeysInside state)
    (current : after.currentSyncCommittee = state.currentSyncCommittee)
    (next : after.nextSyncCommittee = state.nextSyncCommittee)
    (keys : validatorKeys state <+: validatorKeys after) : SyncKeysInside after := by
  intro during
  rw [current, next]
  exact ⟨fun key member => keys.subset ((inside during).1 key member),
    fun key member => keys.subset ((inside during).2 key member)⟩

/-- A committee whose keys belong to activated validators has only keys of validators. -/
private theorem SyncKeysInside.of_assigned (assigned : SyncCommitteeKeys state) :
    SyncKeysInside state := by
  have project (key) (bound : Nat) (found : ∃ (i : Nat) (v : Validator),
      state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch.toNat ≤ bound) :
      key ∈ validatorKeys state := by
    obtain ⟨i, v, read, rfl, _⟩ := found
    exact List.mem_map.mpr ⟨v, by simpa using Array.mem_of_getElem? read, rfl⟩
  exact fun during => ⟨fun key member => project key _ ((assigned during).1 key member),
    fun key member => project key _ ((assigned during).2 key member)⟩

/-- A stage of an epoch keeps the property: only one stage changes a committee, by a draw. -/
private theorem SyncKeysInside.epochStage (altair : .altair ≤ fork) {stage : EpochStage}
    (inside : SyncKeysInside state) (edge : EpochStage.Edge config checks stage state after) :
    SyncKeysInside after := by
  by_cases sync : stage = .syncCommittees
  · subst sync
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i during
      simp only [Consensus.processSyncCommitteeUpdates, bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨committee, drawn, rfl⟩ := edge
        refine fun _ => ⟨(inside during).2, fun key member => ?_⟩
        obtain ⟨i, v, read, rfl, _⟩ := getNextSyncCommittee_keys during.2 drawn key member
        exact List.mem_map.mpr ⟨v, by simpa using Array.mem_of_getElem? read, rfl⟩
      · cases edge
        exact inside
    · cases edge
      exact inside
  have kept := SyncCommitteeKeys.stage_keeps altair sync edge
  refine inside.of_kept kept.1 kept.2 ?_
  by_cases first : stage = .justification
  · subst first
    simp only [EpochStage.Edge] at edge
    simp only [validatorKeys, (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1]
    exact List.prefix_refl _
  · exact (edge.frame first).pubkeysPrefix

/-- A slot keeps the property. -/
private theorem SyncKeysInside.advanceSlot (inside : SyncKeysInside state)
    (computed : advanceSlot config checks state = .ok after) : SyncKeysInside after := by
  by_cases altair : .altair ≤ fork
  case neg => exact fun during => absurd during.1 altair
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : SyncKeysInside run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    rw [same]
    exact inside.of_kept rfl rfl (List.prefix_refl _)
  suffices epoched : SyncKeysInside run.epoched from
    epoched.of_kept rfl rfl (List.prefix_refl _)
  obtain ⟨-, epochOk⟩ | ⟨-, same⟩ := epochIfLast_cases run.epochedOk
  · exact (processEpoch_trace epochOk).transport
      (fun a b => SyncKeysInside a → SyncKeysInside b) (fun _ held => held)
      (fun one two held => two (one held))
      (fun _ _ _ _ ok held => held.epochStage altair (EpochStage.action_cases.mp ok)) cached
  · rw [same]
    exact cached

/-- An upgrade keeps the property: the one to Altair draws both committees, and later ones carry. -/
private theorem syncKeysInside_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (inside : SyncKeysInside pre.state) (ok : upgradeNext config checks pre = .ok post) :
    SyncKeysInside post.val.state := by
  obtain ⟨assigned, same⟩ := SyncCommitteeKeys.upgradeNextStep ok
  by_cases altair : .altair ≤ pre.fork
  · intro during
    have before : .altair ≤ pre.fork ∧ pre.fork < .izar :=
      ⟨altair, Nat.lt_trans post.property during.2⟩
    have keys := (upgradeFrame_upgradeNext ok).pubkeysPrefix during.2
    obtain ⟨current, next⟩ := same during before
    rw [current, next]
    exact ⟨fun key member => keys.subset ((inside before).1 key member),
      fun key member => keys.subset ((inside before).2 key member)⟩
  · exact .of_assigned (assigned fun during => absurd during.1 altair)

/-- **A slot keeps the keys of both sync committees in the registry**, with its upgrades. -/
theorem SyncKeysInside.advanceSlotAcross {x y : ForkedBeaconState preset}
    (inside : SyncKeysInside x.state)
    (computed : Consensus.advanceSlotAcross config checks x = .ok y) :
    SyncKeysInside y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp computed
  exact processUpgrades_induction (property := fun s : ForkedBeaconState preset =>
    SyncKeysInside s.state) (forked := ⟨x.fork, advanced⟩)
    (fun held ok => syncKeysInside_upgradeNext held ok) (inside.advanceSlot slotOk) upgrades

/-- A block keeps the keys of both sync committees in the registry. -/
theorem SyncKeysInside.processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (inside : SyncKeysInside state)
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    SyncKeysInside after := by
  have same := SameSyncCommittees.processBlock computed
  exact inside.of_kept same.1 same.2.1 (frame_processBlock computed).pubkeysPrefix

/-- **Each step of a run keeps the keys of both sync committees in the registry.** -/
theorem Step.syncKeysInside {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (inside : SyncKeysInside x.state) : SyncKeysInside y.state := by
  cases step with
  | slot ok => exact inside.advanceSlotAcross ok
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact inside.processBlock blockRun.processedOk

/-- **A run keeps the keys of both sync committees in the registry**, from any first state. -/
theorem Run.syncKeysInside {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (inside : SyncKeysInside x.state) : SyncKeysInside y.state := by
  induction run with
  | nil => exact inside
  | snoc _ step ih => exact step.syncKeysInside ih

end EthLib.Consensus
