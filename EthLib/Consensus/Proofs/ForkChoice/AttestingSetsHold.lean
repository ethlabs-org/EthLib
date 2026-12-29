module

public import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
import EthLib.Consensus.Proofs.Transition.AttestingSetsSized

/-!
# Proofs: the block states of a reachable store have well formed attesting sets

A store stays within one fork.

So each block state follows the state of its parent by slots and a block.

Before PQ no attesting set is read.

So before PQ the sets are well formed trivially (`AttestingSetsWellFormed.of_lt`).

From PQ each slot and each block keeps them, as a run does.

So when the anchor state's sets are well formed, every block state's are.

In that case a pulled-up head state's are well formed too.

This replaces the attester records that the store invariant carried before the ring.

The anchor premise holds before PQ by `AttestingSetsWellFormed.of_lt`.

At or after the upgrade it holds on any state that a run reaches from a state before PQ.

`Run.attestingSetsWellFormed` carries it along the run (`of_run_of_lt`).

It carries it through `upgradeToIzar1880_attestingSetsWellFormed` at the boundary.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Some count of slots keeps the attesting sets well formed. -/
private theorem AttestingSetsWellFormed.of_advanceSlots
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        AttestingSetsWellFormed state → AttestingSetsWellFormed after
  | 0, state, after, computed, held => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ held
  | count + 1, state, after, computed, held => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    by_cases pq : .pq ≤ fork
    · exact AttestingSetsWellFormed.of_advanceSlots lookahead rest
        (held.of_advanceSlot lookahead pq nextOk)
    · exact .of_lt (Nat.lt_of_not_le pq) _

/-- Advancing to a later slot keeps the attesting sets well formed. -/
theorem AttestingSetsWellFormed.of_processSlots
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {slot : Slot} (computed : processSlots config checks state slot = .ok after)
    (held : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact AttestingSetsWellFormed.of_advanceSlots lookahead advanced held

/-- A block keeps the attesting sets well formed.

It keeps every set read, the registry, the epoch and activity. -/
theorem AttestingSetsWellFormed.of_processBlock
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (held : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  have frame := frame_processBlock computed
  exact held.of_kept lookahead (setsKept_processBlock computed) frame.registryGrows
    (UInt64.le_of_eq (by simp only [getCurrentEpoch, frame.slot]))
    (activeKept_processBlock computed)

/-- The state transition of a block keeps the attesting sets well formed. -/
theorem AttestingSetsWellFormed.of_stateTransition
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after)
    (held : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (held.of_processSlots lookahead run.advancedOk).of_processBlock lookahead
    run.block.processedOk

/-- A state that a run reaches from a state before PQ has well formed attesting sets.

The run can include pre-Izar blocks with attester slashings.

The specification's fork choice rejects such blocks during the EIP-8560 pause.

This discharges the anchor premise below for an anchor reached from genesis. -/
theorem AttestingSetsWellFormed.of_run_of_lt
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (before : first.fork < .pq) : AttestingSetsWellFormed last.state :=
  run.attestingSetsWellFormed lookahead (.of_lt before _)

/-- Each block state of a store has well formed attesting sets. -/
def Store.SetsHold (store : Store preset fork) : Prop :=
  ∀ {root : Root} {state : BeaconState preset fork},
    store.blockStates[root]? = some state → AttestingSetsWellFormed state

/-- A block keeps the attesting sets of each block state well formed. -/
theorem Store.onBlock_setsHold
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {store after : Store preset fork} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} (holds : store.SetsHold)
    (added : store.onBlock config checks sources signed = .ok after) : after.SetsHold := by
  obtain same | ⟨blockRoot, -, -, -, pre, state, found, transition, states⟩ :=
    Store.onBlock_same_or_insert added
  · subst same
    exact holds
  intro root kept keptFound
  rw [states, Std.TreeMap.getElem?_insert] at keptFound
  split at keptFound
  · cases keptFound
    exact (holds found).of_stateTransition lookahead transition
  · exact holds keptFound

/-- Take a reachable store whose anchor state has well formed attesting sets.

**Then the block states of the store have well formed attesting sets.** -/
theorem Store.Reachable.attestingSetsWellFormed_of_blockState
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : AttestingSetsWellFormed anchorState) {root : Root}
    {state : BeaconState preset fork} (found : store.blockStates[root]? = some state) :
    AttestingSetsWellFormed state := by
  revert root state found
  show store.SetsHold
  induction reachable with
  | anchor made =>
    obtain ⟨root, -, -, states⟩ := getForkchoiceStore_maps made
    intro blockRoot state found
    rw [states, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact anchor
    · simp at found
  | tick _ ticked ih =>
    intro root state found
    exact ih (by rwa [(Store.onTick_frame ticked).2.2.2] at found)
  | block _ added ih => exact Store.onBlock_setsHold lookahead ih added
  | attestation _ attested ih =>
    intro root state found
    exact ih (by rwa [(Store.onAttestation_frame attested).2.2.1] at found)
  | attesterSlashing _ slashed ih =>
    intro root state found
    exact ih (by rwa [(Store.onAttesterSlashing_frame slashed).2.2.1] at found)
  | payloadAttestation _ voted ih =>
    intro root state found
    exact ih (by rwa [(onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2] at found)
  | envelope _ accepted ih =>
    intro root state found
    exact ih (by rwa [(Store.onExecutionPayloadEnvelope_frame accepted).2.2] at found)

/-- Take a reachable store whose anchor state has well formed attesting sets.

Then the pulled-up head state of the store has well formed attesting sets. -/
theorem Store.Reachable.attestingSetsWellFormed_of_getPulledUpHeadState
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : AttestingSetsWellFormed anchorState) {head : Root}
    {state : BeaconState preset fork}
    (pulled : store.getPulledUpHeadState config head = .ok state) :
    AttestingSetsWellFormed state := by
  unfold Store.getPulledUpHeadState at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨headState, found, _, _, pulled⟩ := pulled
  have held := reachable.attestingSetsWellFormed_of_blockState lookahead anchor
    (Store.blockState_ok_iff.mp found)
  split at pulled
  · simp only [bind_ok_iff] at pulled
    obtain ⟨_, _, processed⟩ := pulled
    exact held.of_processSlots lookahead (Base.mapError_ok_iff.mp processed)
  · simp only [pure, Except.pure, Except.ok.injEq] at pulled
    subst pulled
    exact held

/-! ## The range alone

Readers that need only the range take it without the lookahead bound.

They use `AttestingSetsInRange.of_advanceSlot`. -/

/-- Some count of slots keeps the members of the attesting sets in range. -/
private theorem AttestingSetsInRange.of_advanceSlots :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        AttestingSetsInRange state → AttestingSetsInRange after
  | 0, state, after, computed, held => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ held
  | count + 1, state, after, computed, held => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    by_cases pq : .pq ≤ fork
    · exact AttestingSetsInRange.of_advanceSlots rest
        (AttestingSetsInRange.of_advanceSlot pq nextOk held)
    · exact .of_lt (Nat.lt_of_not_le pq) _

/-- Advancing to a later slot keeps the members of the attesting sets in range. -/
theorem AttestingSetsInRange.of_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after)
    (held : AttestingSetsInRange state) : AttestingSetsInRange after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact AttestingSetsInRange.of_advanceSlots advanced held

/-- The state transition of a block keeps the members of the attesting sets in range. -/
theorem AttestingSetsInRange.of_stateTransition {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after)
    (held : AttestingSetsInRange state) : AttestingSetsInRange after := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  have slots := held.of_processSlots run.advancedOk
  exact slots.of_kept (setsKept_processBlock run.block.processedOk)
    (frame_processBlock run.block.processedOk).registryGrows

/-- Each block state of a store has its attesting-set members in range. -/
def Store.SetsInRange (store : Store preset fork) : Prop :=
  ∀ {root : Root} {state : BeaconState preset fork},
    store.blockStates[root]? = some state → AttestingSetsInRange state

/-- Take a reachable store whose anchor state has its attesting-set members in range.

**Then the block states of the store have their attesting-set members in range.** -/
theorem Store.Reachable.attestingSetsInRange_of_blockState
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : AttestingSetsInRange anchorState) {root : Root}
    {state : BeaconState preset fork} (found : store.blockStates[root]? = some state) :
    AttestingSetsInRange state := by
  revert root state found
  show store.SetsInRange
  induction reachable with
  | anchor made =>
    obtain ⟨root, -, -, states⟩ := getForkchoiceStore_maps made
    intro blockRoot state found
    rw [states, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found
      exact anchor
    · simp at found
  | tick _ ticked ih =>
    intro root state found
    exact ih (by rwa [(Store.onTick_frame ticked).2.2.2] at found)
  | block _ added ih =>
    obtain same | ⟨blockRoot, -, -, -, pre, state, found, transition, states⟩ :=
      Store.onBlock_same_or_insert added
    · subst same
      exact ih
    intro root kept keptFound
    rw [states, Std.TreeMap.getElem?_insert] at keptFound
    split at keptFound
    · cases keptFound
      exact (ih found).of_stateTransition transition
    · exact ih keptFound
  | attestation _ attested ih =>
    intro root state found
    exact ih (by rwa [(Store.onAttestation_frame attested).2.2.1] at found)
  | attesterSlashing _ slashed ih =>
    intro root state found
    exact ih (by rwa [(Store.onAttesterSlashing_frame slashed).2.2.1] at found)
  | payloadAttestation _ voted ih =>
    intro root state found
    exact ih (by rwa [(onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2] at found)
  | envelope _ accepted ih =>
    intro root state found
    exact ih (by rwa [(Store.onExecutionPayloadEnvelope_frame accepted).2.2] at found)

/-- Take a reachable store whose anchor state has its attesting-set members in range.

Then the pulled-up head state of the store has its attesting-set members in range. -/
theorem Store.Reachable.attestingSetsInRange_of_getPulledUpHeadState
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : AttestingSetsInRange anchorState) {head : Root}
    {state : BeaconState preset fork}
    (pulled : store.getPulledUpHeadState config head = .ok state) :
    AttestingSetsInRange state := by
  unfold Store.getPulledUpHeadState at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨headState, found, _, _, pulled⟩ := pulled
  have held := reachable.attestingSetsInRange_of_blockState anchor
    (Store.blockState_ok_iff.mp found)
  split at pulled
  · simp only [bind_ok_iff] at pulled
    obtain ⟨_, _, processed⟩ := pulled
    exact held.of_processSlots (Base.mapError_ok_iff.mp processed)
  · simp only [pure, Except.pure, Except.ok.injEq] at pulled
    subst pulled
    exact held

/-! ## Sets without repeats

Readers that need only that no set names a validator twice take these. -/

/-- Advancing to a later slot keeps the attesting sets without repeats. -/
theorem AttestingSetsNodup.of_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after)
    (nodup : AttestingSetsNodup state) : AttestingSetsNodup after := by
  by_cases pq : .pq ≤ fork
  swap
  · exact (AttestingSetsWellFormed.of_lt (Nat.lt_of_not_le pq) _).nodup
  exact relation_of_advanceSlots
    (fun s t : BeaconState preset fork => AttestingSetsNodup s → AttestingSetsNodup t)
    (fun _ held => held) (fun one two held => two (one held))
    (fun ok held => AttestingSetsNodup.of_advanceSlot pq ok held)
    (processSlots_ok_iff.mp computed).2 nodup

/-- Take a reachable store whose anchor state has its attesting sets without repeats.

Then the block states of the store have their attesting sets without repeats. -/
theorem Store.Reachable.attestingSetsNodup_of_blockState
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : AttestingSetsNodup anchorState) {root : Root}
    {state : BeaconState preset fork} (found : store.blockStates[root]? = some state) :
    AttestingSetsNodup state :=
  reachable.blockState_induction reachable.blockStatesFromParents
    (fun _ state => AttestingSetsNodup state) (fun _ _ => anchor)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ transition previous => by
      obtain ⟨run, rfl⟩ := stateTransition_steps transition
      exact (previous.of_processSlots run.advancedOk).of_kept
        (setsKept_processBlock run.block.processedOk)) found

end EthLib.Consensus
