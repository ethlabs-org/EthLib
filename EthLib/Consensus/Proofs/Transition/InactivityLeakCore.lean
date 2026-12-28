module

public import EthLib.Consensus.Proofs.Transition.InactivityLeakRun
public import EthLib.Consensus.Proofs.Transition.InactivityLeakStake
public import EthLib.Consensus.Proofs.Transition.InactivityLeakVoterRun
public import EthLib.Consensus.Proofs.Transition.IneligibleRewardsPq
public import EthLib.Consensus.Proofs.Transition.EpochParticipation
public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.PendingTail
public import EthLib.Consensus.Proofs.Transition.InactivityLeakEpoch
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: from PQ, an inactivity leak restores two thirds of a frozen core

From PQ, justification compares the target votes of the core with the stake of the core.

During a leak, a core with a member still active admits no one (`computeCoreIndicesFrom_leak`).

Each core is then the previous one, less the members that left, in its order.

Along a run of such epochs, the core read at the end is part of every earlier core.

That is `coreFrozen_of_leakRun`.

A member of the core is in each epoch's attesting set, so it is eligible for the leak's penalty.

That is `eligibleAtPosition_of_mem_core`, which the trace bound of the leak needs.

So the per-validator bound of `InactivityLeakRun` applies to each absent member of the core.

That is `core_effectiveBalance_le_of_leakRun`, for the core of the last epoch or the next.

`twoThirds_of_leakRun_core` is the stake lemma, the PQ form of `twoThirds_of_leakRun`.

It bounds the core's total by an arbitrary list of voters, read in the final state.

`twoThirds_of_coreTarget_leakRun` is the recovery statement.

Its voters are the core's unslashed target voters, read by `getCoreTargetBalance`.

Their stake is read at the start, and only offline members that survive in the final core count.

Some visited state does not leak, or finality advances, or a write leaves no survivor.

That is a write after which no member of the next core is active, before any refill.

Otherwise the core's target votes hold two thirds of its stake.

An ineligible validator keeps its score in the inactivity updates.

It keeps its balance in the rewards and penalties (`untouched_of_not_eligible`).

So an unslashed offline validator outside the core moves there only after epochs it is drawn.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## One epoch freezes the core -/

/-- The attesting set that `computeAttestingSet` returns holds the core it is given. -/
theorem computeAttestingSet_core {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {attestingSet : AttestingSet preset}
    (computed : computeAttestingSet config state epoch core candidates = .ok attestingSet) :
    attestingSet.core.data.toList = core := by
  unfold computeAttestingSet at computed
  obtain ⟨orbit, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedCore, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedOrbit, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  exact toAttestingSetIndices_ok coreOk

/-- In a leak, a core with a member still active at the epoch is the previous core, filtered.

The members that stay keep the order of the previous core, and the state is unchanged.

Otherwise no member of the previous core is active at the epoch: none survives, before any refill.
-/
theorem computeCoreIndicesFrom_leak {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (leak : inInactivityLeak state = .ok true) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      ((∀ index ∈ previousSet.core.data.toList, ∀ validator,
          state.validators.data[index.toNat]? = some validator →
            isActiveValidator validator epoch = false) ∨
        after = state ∧ core.Sublist previousSet.core.data.toList) := by
  unfold computeCoreIndicesFrom at computed
  obtain ⟨previousEpoch, previousEpochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previousSet, previousOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨active, activeOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, activeMem⟩ := activeKept_spec activeOk
  refine ⟨previousEpoch, previousSet, previousEpochOk, previousOk, ?_⟩
  by_cases none : ∀ index ∈ previousSet.core.data.toList, ∀ validator,
      state.validators.data[index.toNat]? = some validator →
        isActiveValidator validator epoch = false
  · exact .inl none
  refine .inr ?_
  -- Some member of the previous core is active, so the kept list is not empty.
  simp only [not_forall, Bool.not_eq_false] at none
  obtain ⟨index, member, validator, found, isActive⟩ := none
  have kept : index ∈ active := (activeMem index).mpr ⟨member, validator, found, isActive⟩
  have nonempty : active.eraseDups.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨index, List.mem_eraseDups.mpr kept⟩
  obtain ⟨flag, flagOk, computed⟩ := bind_ok_iff.mp computed
  rw [leak] at flagOk
  cases flagOk
  simp only [nonempty, Bool.not_false, Bool.and_self, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨rfl, rfl⟩ := computed
  exact ⟨rfl, List.filter_sublist⟩

/-- In a leak, the update writes for epoch `w = current + MIN_SEED_LOOKAHEAD + 1` a frozen core.

That core is part of the core of `w - 1`, in its order.

Otherwise no member of the core of `w - 1` is active at `w`. -/
theorem processAttestingSetUpdate_core_leak {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after)
    (leak : inInactivityLeak state = .ok true) :
    ∃ (w : Epoch) (written previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      getAttestingSet after pq w = .ok written ∧
      liftArith (subChecked w 1) = .ok (w - 1) ∧
      getAttestingSet state pq (w - 1) = .ok previous ∧
      ((∀ index ∈ previous.core.data.toList, ∀ validator,
          state.validators.data[index.toNat]? = some validator →
            isActiveValidator validator w = false) ∨
        written.core.data.toList.Sublist previous.core.data.toList) := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨previousEpoch, previous, previousEpochOk, previousOk, cases⟩ :=
    computeCoreIndicesFrom_leak coreOk leak
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk
  have writtenCore := computeAttestingSet_core writtenOk
  have epochNat : epoch.toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    obtain ⟨mid, first, second⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
    have := (addChecked_ok_iff.mp first).2
    have := (addChecked_ok_iff.mp second).2
    simp only [UInt64.toNat_one] at *
    omega
  -- The epoch before the update epoch.
  have previousEq : previousEpoch = epoch - 1 := by
    obtain ⟨le, eq⟩ := subChecked_ok_iff.mp (mapError_ok_iff.mp previousEpochOk)
    apply UInt64.toNat_inj.mp
    rw [eq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]
  subst previousEq
  refine ⟨epoch, written, previous, epochNat, ?_, previousEpochOk, ?_, ?_⟩
  · unfold getAttestingSet
    dsimp only
    rw [show readCircular ring epoch = .ok written by
      rw [← readCircular_writeCircular ringOk]]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  · exact previousOk
  · rcases cases with none | ⟨-, sub⟩
    · exact .inl fun index member validator found => none index member validator found
    · exact .inr (writtenCore ▸ sub)

/-- The update keeps the registry. -/
theorem processAttestingSetUpdate_validators {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after) :
    after.validators = state.validators := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  rfl

/-- The stage after the update, the PTC window, keeps the registry. -/
theorem validators_of_tail {stage : EpochStage}
    (member : stage ∈ EpochStage.stagesAfter .attestingSetUpdate)
    {state after : BeaconState preset fork}
    (computed : EpochStage.action config checks stage state = .ok after) :
    after.validators = state.validators := by
  have edge := EpochStage.action_cases.mp computed
  cases stage <;> first
    | exact absurd member (by decide)
    | simp only [EpochStage.Edge] at edge
  · split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · rw [edge]

/-- From PQ, an epoch transition in a leak that does not advance finality freezes the core.

Let `c` be the current epoch and `w = c + MIN_SEED_LOOKAHEAD + 1`.

The core it writes for `w` is part of the core of `w - 1`, in its order.

Otherwise no member of the core of `w - 1` is active at `w` after it.

Then none survives, before any refill. -/
theorem processEpoch_core_leak (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (leak : isInInactivityLeak state = .ok true)
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch) :
    ∃ (w : Epoch) (written previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      getAttestingSet after pq w = .ok written ∧
      getAttestingSet state pq (w - 1) = .ok previous ∧
      ((∀ index ∈ previous.core.data.toList, ∀ validator,
          after.validators.data[index.toNat]? = some validator →
            isActiveValidator validator w = false) ∨
        written.core.data.toList.Sublist previous.core.data.toList) := by
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  -- The stages from the update on keep the slot and the finalized checkpoint.
  have tailFrame : after.slot = next.slot ∧
      after.finalizedCheckpoint = next.finalizedCheckpoint :=
    tail.transport
      (fun (s t : BeaconState preset fork) =>
        t.slot = s.slot ∧ t.finalizedCheckpoint = s.finalizedCheckpoint)
      (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
      (fun stage member _ _ run => frame_epochStage run (fun same => by
        subst same; exact absurd member (by decide)))
  have updateFrame := frame_epochStage updated (by decide)
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  have slotAfter : after.slot = state.slot := by
    rw [frame.slot, processJustificationAndFinalization_slot justifiedOk]
  -- The state that the update reads still leaks.
  have leakBefore : inInactivityLeak before = .ok true := by
    refine inInactivityLeak_eq_ok_iff.mpr (isInInactivityLeak_of_slot_le leak ?_ ?_)
    · rw [← updateFrame.1, ← tailFrame.1, slotAfter]
    · rw [← updateFrame.2, ← tailFrame.2]
      exact stalled
  -- The stages before the update keep the ring and the epoch.
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have epochBefore : getCurrentEpoch before = getCurrentEpoch state := by
    simp only [getCurrentEpoch]
    rw [← updateFrame.1, ← tailFrame.1, slotAfter]
  obtain ⟨w, written, previous, wNat, writtenOk, -, previousOk, cases⟩ :=
    processAttestingSetUpdate_core_leak edge leakBefore
  -- The update and the stages after it keep the registry.
  have registry : after.validators = before.validators := by
    have tailKeeps : after.validators = next.validators :=
      tail.transport (fun (s t : BeaconState preset fork) => t.validators = s.validators)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ member _ _ ok => validators_of_tail member ok)
    rw [tailKeeps, processAttestingSetUpdate_validators edge]
  refine ⟨w, written, previous, epochBefore ▸ wNat, ?_, ?_, ?_⟩
  · rw [tailSets.getAttestingSet_eq]
    exact writtenOk
  · rw [← headSets.getAttestingSet_eq]
    exact previousOk
  · rw [registry]
    exact cases

/-- From PQ, the slot that ends an epoch of a leak, without advancing finality, freezes the core.

Take `MIN_SEED_LOOKAHEAD = 1` and three slots in the ring, as on mainnet and minimal.

The slot moves to the next epoch, and keeps the reads of the current epoch and the next.

It writes the core of the epoch after next, part of the core of the next epoch.

Otherwise no member of the core of the next epoch is active two epochs on.

Then none survives, before any refill. -/
theorem advanceSlot_core_leak (pq : .pq ≤ fork) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (slots : preset.ATTESTING_SET_EPOCHS = 3) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (ends : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    (leak : isInInactivityLeak state = .ok true)
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch) :
    (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 ∧
      (∀ e : Epoch, (getCurrentEpoch state).toNat ≤ e.toNat →
        e.toNat ≤ (getCurrentEpoch state).toNat + 1 →
          getAttestingSet after pq e = getAttestingSet state pq e) ∧
      ∃ (w : Epoch) (written previous : AttestingSet preset),
        w.toNat = (getCurrentEpoch state).toNat + 2 ∧
        getAttestingSet after pq w = .ok written ∧
        getAttestingSet state pq (w - 1) = .ok previous ∧
        ((∀ index ∈ previous.core.data.toList, ∀ validator,
            after.validators.data[index.toNat]? = some validator →
              isActiveValidator validator w = false) ∨
          written.core.data.toList.Sublist previous.core.data.toList) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨writes, cached⟩ := processSlot_ok run.cachedOk
  have nextEq : run.next = state.slot + 1 := by
    apply UInt64.toNat_inj.mp
    have size := UInt64.toNat_lt_size run.next
    rw [UInt64.toNat_add, run.next_toNat, UInt64.toNat_one]
    rw [run.next_toNat] at size
    exact (Nat.mod_eq_of_lt size).symm
  have boundary : run.next % preset.SLOTS_PER_EPOCH = 0 := nextEq ▸ ends
  have epoch : processEpoch config checks run.cached = .ok run.epoched := by
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, ok⟩ | ⟨off, -⟩
    · exact ok
    · exact absurd boundary off
  -- The caching keeps the slot, the finalized checkpoint, the ring and the registry.
  have cachedSlot : run.cached.slot = state.slot := by rw [cached]
  have cachedFinal : run.cached.finalizedCheckpoint = state.finalizedCheckpoint := by
    rw [cached]
  have cachedSets : ∀ e, getAttestingSet run.cached pq e = getAttestingSet state pq e := by
    intro e; rw [cached]; rfl
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch state := by
    simp only [getCurrentEpoch, cachedSlot]
  have leakCached : isInInactivityLeak run.cached = .ok true :=
    isInInactivityLeak_of_slot_le leak (by rw [cachedSlot])
      (by rw [cachedFinal]; exact UInt64.le_refl _)
  have step := nextSlot_epoch_of_boundary run.next_toNat boundary
  have epochAfter : (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact step
  obtain ⟨w, written, previous, wNat, writtenOk, previousOk, cases⟩ :=
    processEpoch_core_leak pq epoch leakCached (by rw [cachedFinal]; exact stalled)
  refine ⟨epochAfter, fun e low high => ?_, w, written, previous, ?_, writtenOk, ?_, cases⟩
  · exact getAttestingSet_advanceSlot pq computed
      (RingApart.of_window lookahead slots high (by omega))
  · rw [wNat, cachedEpoch, lookahead]
    rfl
  · rw [← cachedSets]
    exact previousOk

/-! ## The steps between epoch transitions keep the core -/

/-- A slot that ends no epoch keeps the current epoch and every read of the ring. -/
theorem keepsSets_of_advanceSlot (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (ok : advanceSlot config checks state = .ok after)
    (inside : (state.slot + 1) % preset.SLOTS_PER_EPOCH ≠ 0) :
    getCurrentEpoch after = getCurrentEpoch state ∧
      ∀ e, getAttestingSet after pq e = getAttestingSet state pq e := by
  -- The next slot is in the same epoch, so the slot runs no epoch transition.
  have sum := advanceSlot_slot ok
  have same : getCurrentEpoch after = getCurrentEpoch state := by
    apply UInt64.toNat_inj.mp
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, sum]
    have off : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 := by
      intro zero
      apply inside
      apply UInt64.toNat_inj.mp
      have size : state.slot.toNat + 1 < 2 ^ 64 := by
        have := UInt64.toNat_lt_size after.slot
        rw [sum] at this
        exact this
      rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt size, zero]
      rfl
    exact Nat.succ_div_of_not_dvd fun dvd => off (Nat.mod_eq_zero_of_dvd dvd)
  refine ⟨same, fun e => getAttestingSet_advanceSlot pq ok fun c low high => ?_⟩
  rw [same] at high
  exact absurd (UInt64.lt_of_lt_of_le high low) (UInt64.lt_irrefl _)

/-- A step between two epoch transitions keeps the current epoch and every read of the ring. -/
theorem QuietStep.keepsSets (pq : .pq ≤ fork) {index : Nat} {key : Cryptography.Bls.BLSPubkey}
    {state after : BeaconState preset fork}
    (step : QuietStep config checks index key state after) :
    getCurrentEpoch after = getCurrentEpoch state ∧
      ∀ e, getAttestingSet after pq e = getAttestingSet state pq e := by
  cases step with
  | slot ok inside => exact keepsSets_of_advanceSlot pq ok inside
  | block engine block ok =>
    exact ⟨by simp only [getCurrentEpoch, processBlock_slot ok],
      getAttestingSet_processBlock pq ok⟩

/-- A voter's step between two epoch transitions keeps the current epoch and the ring. -/
theorem VoterStep.keepsSets (pq : .pq ≤ fork) {index : Nat} {key : Cryptography.Bls.BLSPubkey}
    {state after : BeaconState preset fork}
    (step : VoterStep config checks index key state after) :
    getCurrentEpoch after = getCurrentEpoch state ∧
      ∀ e, getAttestingSet after pq e = getAttestingSet state pq e := by
  cases step with
  | slot ok inside => exact keepsSets_of_advanceSlot pq ok inside
  | block engine block ok =>
    exact ⟨by simp only [getCurrentEpoch, processBlock_slot ok],
      getAttestingSet_processBlock pq ok⟩

/-- A voter's steps between two epoch transitions keep the current epoch and the ring. -/
theorem voterSteps_keepsSets (pq : .pq ≤ fork) {index : Nat} {key : Cryptography.Bls.BLSPubkey}
    {state after : BeaconState preset fork}
    (steps : Relation.ReflTransGen (VoterStep config checks index key) state after) :
    getCurrentEpoch after = getCurrentEpoch state ∧
      ∀ e, getAttestingSet after pq e = getAttestingSet state pq e := by
  induction steps with
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | tail _ step kept =>
    obtain ⟨epoch, sets⟩ := step.keepsSets pq
    exact ⟨epoch.trans kept.1, fun e => (sets e).trans (kept.2 e)⟩

/-- Steps between two epoch transitions keep the current epoch and every read of the ring. -/
theorem quietSteps_keepsSets (pq : .pq ≤ fork) {index : Nat} {key : Cryptography.Bls.BLSPubkey}
    {state after : BeaconState preset fork}
    (steps : Relation.ReflTransGen (QuietStep config checks index key) state after) :
    getCurrentEpoch after = getCurrentEpoch state ∧
      ∀ e, getAttestingSet after pq e = getAttestingSet state pq e := by
  induction steps with
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | tail _ step kept =>
    obtain ⟨epoch, sets⟩ := step.keepsSets pq
    exact ⟨epoch.trans kept.1, fun e => (sets e).trans (kept.2 e)⟩

/-! ## A member of the core is eligible -/

/-- From PQ, a member of the core of the previous epoch is eligible for its rewards and penalties.

Each position of the registry must fit 64 bits. -/
theorem eligibleAtPosition_of_mem_core (pq : .pq ≤ fork) {state : BeaconState preset fork}
    (indexable : state.RegistryIndexable) {attestingSet : AttestingSet preset}
    (held : getAttestingSet state pq (getPreviousEpoch state) = .ok attestingSet) {j : Nat}
    (inside : j < state.validators.data.size)
    (member : j.toUInt64 ∈ attestingSet.core.data.toList) (validator : Validator) :
    eligibleAtPosition state validator j = true := by
  unfold eligibleAtPosition
  simp only [pq, ↓reduceIte, Bool.or_eq_true]
  refine .inl ((markIndices_getD_iff indexable inside _).mpr ?_)
  unfold getActiveValidatorIndices
  simp only [pq, ↓reduceDIte, held, AttestingSet.members_eq_mergeSort]
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_append]
  exact .inl member

/-! ## Along a run, the core freezes -/

/-- The cores of the previous, current and next epochs of a state are nested, in their order.

Each is part of the one before. -/
def CoreNested (pq : .pq ≤ fork) (state : BeaconState preset fork) : Prop :=
  ∃ previous current next : AttestingSet preset,
    getAttestingSet state pq (getPreviousEpoch state) = .ok previous ∧
    getAttestingSet state pq (getCurrentEpoch state) = .ok current ∧
    getAttestingSet state pq (getCurrentEpoch state + 1) = .ok next ∧
    next.core.data.toList.Sublist current.core.data.toList ∧
    current.core.data.toList.Sublist previous.core.data.toList

/-- One transition of the run keeps the cores nested, or empties the next core.

The core read at the next state is then part of the core read at this one. -/
private theorem coreNested_step (pq : .pq ≤ fork) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (slots : preset.ATTESTING_SET_EPOCHS = 3)
    {state slotted next : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok slotted)
    (ends : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    (steps : getCurrentEpoch next = getCurrentEpoch slotted ∧
      ∀ e, getAttestingSet next pq e = getAttestingSet slotted pq e)
    (leak : isInInactivityLeak state = .ok true)
    (stalled : slotted.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch)
    (nested : CoreNested pq state) :
    (∃ (w : Epoch) (previous : AttestingSet preset),
        w.toNat = (getCurrentEpoch state).toNat + 2 ∧
        getAttestingSet state pq (w - 1) = .ok previous ∧
        ∀ index ∈ previous.core.data.toList, ∀ validator,
          slotted.validators.data[index.toNat]? = some validator →
            isActiveValidator validator w = false) ∨
      (getCurrentEpoch next).toNat = (getCurrentEpoch state).toNat + 1 ∧ CoreNested pq next ∧
        ∀ later earlier : AttestingSet preset,
          getAttestingSet next pq (getCurrentEpoch next) = .ok later →
          getAttestingSet state pq (getCurrentEpoch state) = .ok earlier →
            later.core.data.toList.Sublist earlier.core.data.toList := by
  obtain ⟨epochAfter, kept, w, written, previous, wNat, writtenOk, previousOk, cases⟩ :=
    advanceSlot_core_leak pq lookahead slots computed ends leak stalled
  rcases cases with none | frozen
  · exact .inl ⟨w, previous, wNat, previousOk, none⟩
  refine .inr ?_
  obtain ⟨P, C, N, POk, COk, NOk, NC, CP⟩ := nested
  obtain ⟨sameEpoch, sameSets⟩ := steps
  set c := getCurrentEpoch state with hc
  -- The epochs as numbers.
  have wLt := UInt64.toNat_lt_size w
  have cPlus : (c + 1).toNat = c.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  have wPrev : w - 1 = c + 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), cPlus]
    simp only [UInt64.toNat_one]
    omega
  rw [wPrev, NOk, Except.ok.injEq] at previousOk
  subst previousOk
  have nextEpoch : (getCurrentEpoch next).toNat = c.toNat + 1 := by
    rw [sameEpoch]; exact epochAfter
  -- The epochs of the next state, read in the ring.
  have prevEq : getPreviousEpoch next = c := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat, nextEpoch]
    rfl
  have curEq : getCurrentEpoch next = c + 1 := by
    apply UInt64.toNat_inj.mp
    rw [nextEpoch, cPlus]
  have nextEq : getCurrentEpoch next + 1 = w := by
    apply UInt64.toNat_inj.mp
    rw [curEq, UInt64.toNat_add, cPlus, UInt64.toNat_one, wNat]
    exact Nat.mod_eq_of_lt (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  have readC : getAttestingSet next pq (getPreviousEpoch next) = .ok C := by
    rw [prevEq, sameSets, kept c (Nat.le_refl _) (Nat.le_succ _)]
    exact COk
  have readN : getAttestingSet next pq (getCurrentEpoch next) = .ok N := by
    rw [curEq, sameSets, kept (c + 1) (by rw [cPlus]; omega) (by rw [cPlus])]
    exact NOk
  have readW : getAttestingSet next pq (getCurrentEpoch next + 1) = .ok written := by
    rw [nextEq, sameSets]
    exact writtenOk
  refine ⟨nextEpoch, ⟨C, N, written, readC, readN, readW, frozen, NC⟩, ?_⟩
  intro later earlier laterOk earlierOk
  rw [readN, Except.ok.injEq] at laterOk
  rw [COk, Except.ok.injEq] at earlierOk
  subst laterOk earlierOk
  exact NC

/-- From PQ, along a run of leak epochs that do not advance finality, the core freezes.

Take `MIN_SEED_LOOKAHEAD = 1` and three slots in the ring, as on mainnet and minimal.

The steps between transitions keep the current epoch and the ring (`kept`).

At its start the cores of the previous, current and next epochs must be nested.

The writes at `e` and `e + 1` must leak, keep survivors without refill and keep the ring.

Then `C(e + 3) ⊆ C(e + 2) ⊆ C(e + 1)`, and the state at `e + 2` is nested.

Then at some transition no member of the next core is active two epochs on, before any refill.

Otherwise the cores of the last state are nested too.

The core read at the end is then part of each visited state's previous-epoch core. -/
theorem coreFrozen_of_kept (pq : .pq ≤ fork) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (slots : preset.ATTESTING_SET_EPOCHS = 3)
    {states slotted : Nat → BeaconState preset fork} {epochs : Nat}
    -- The run visits a state before each of its epoch transitions.
    (ends : ∀ t < epochs, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    -- The slot that leaves it leads to a second state.
    (epochSlot : ∀ t < epochs, advanceSlot config checks (states t) = .ok (slotted t))
    -- The next visited state keeps the epoch and the attesting sets of that second state.
    (kept : ∀ t < epochs, getCurrentEpoch (states (t + 1)) = getCurrentEpoch (slotted t) ∧
      ∀ e, getAttestingSet (states (t + 1)) pq e = getAttestingSet (slotted t) pq e)
    -- Each visited state leaks.
    (leak : ∀ t < epochs, isInInactivityLeak (states t) = .ok true)
    -- No slot that leaves one raises the finalized epoch.
    (stalled : ∀ t < epochs,
      (slotted t).finalizedCheckpoint.epoch ≤ (states t).finalizedCheckpoint.epoch)
    -- The cores are nested at the start.
    (start : CoreNested pq (states 0)) :
    -- Then at some transition no member of the next core is still active two epochs on.
    (∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
        w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
        getAttestingSet (states t) pq (w - 1) = .ok previous ∧
        ∀ index ∈ previous.core.data.toList, ∀ validator,
          (slotted t).validators.data[index.toNat]? = some validator →
            isActiveValidator validator w = false) ∨
      -- Or the cores of the last state are nested, and the last core is part of each earlier one.
      CoreNested pq (states epochs) ∧ ∃ final : AttestingSet preset,
        getAttestingSet (states epochs) pq (getCurrentEpoch (states epochs)) = .ok final ∧
        ∀ t ≤ epochs, ∃ previous : AttestingSet preset,
          getAttestingSet (states t) pq (getPreviousEpoch (states t)) = .ok previous ∧
          final.core.data.toList.Sublist previous.core.data.toList := by
  by_cases emptied : ∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) pq (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false
  · exact .inl emptied
  refine .inr ?_
  -- Each transition of the run freezes the core.
  have step : ∀ t < epochs, CoreNested pq (states t) → CoreNested pq (states (t + 1)) ∧
      ∀ later earlier : AttestingSet preset,
        getAttestingSet (states (t + 1)) pq (getCurrentEpoch (states (t + 1))) = .ok later →
        getAttestingSet (states t) pq (getCurrentEpoch (states t)) = .ok earlier →
          later.core.data.toList.Sublist earlier.core.data.toList := by
    intro t during nested
    rcases coreNested_step pq lookahead slots (epochSlot t during) (ends t during)
        (kept t during) (leak t during) (stalled t during) nested with stop | ⟨-, next, frozen⟩
    · exact absurd ⟨t, during, stop⟩ emptied
    · exact ⟨next, frozen⟩
  -- By induction, every visited state is nested, and the later cores are part of earlier ones.
  have chain : ∀ n ≤ epochs, CoreNested pq (states n) ∧ ∀ t ≤ n,
      ∀ later earlier : AttestingSet preset,
        getAttestingSet (states n) pq (getCurrentEpoch (states n)) = .ok later →
        getAttestingSet (states t) pq (getCurrentEpoch (states t)) = .ok earlier →
          later.core.data.toList.Sublist earlier.core.data.toList := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨start, fun t le later earlier laterOk earlierOk => ?_⟩
      obtain rfl : t = 0 := Nat.le_zero.mp le
      rw [laterOk, Except.ok.injEq] at earlierOk
      subst earlierOk
      exact List.Sublist.refl _
    | succ n ih =>
      intro le
      obtain ⟨nested, before⟩ := ih (Nat.le_of_succ_le le)
      obtain ⟨nested', frozen⟩ := step n (Nat.lt_of_succ_le le) nested
      refine ⟨nested', fun t tle later earlier laterOk earlierOk => ?_⟩
      rcases Nat.lt_or_eq_of_le tle with lt | rfl
      · -- Through the core of `n`, read at its own state.
        obtain ⟨-, middle, -, -, middleOk, -, -, -⟩ := nested
        exact (frozen later middle laterOk middleOk).trans
          (before t (Nat.le_of_lt_succ lt) middle earlier middleOk earlierOk)
      · rw [laterOk, Except.ok.injEq] at earlierOk
        subst earlierOk
        exact List.Sublist.refl _
  obtain ⟨finalNested, final⟩ := chain epochs (Nat.le_refl _)
  refine ⟨finalNested, ?_⟩
  obtain ⟨-, last, -, -, lastOk, -, -, -⟩ := finalNested
  refine ⟨last, lastOk, fun t le => ?_⟩
  obtain ⟨⟨previous, current, -, previousOk, currentOk, -, -, currentPrevious⟩, -⟩ := chain t le
  exact ⟨previous, previousOk, (final t le last current lastOk currentOk).trans currentPrevious⟩

/-- From PQ, along a run of leak epochs that do not advance finality, the core freezes.

Take `MIN_SEED_LOOKAHEAD = 1` and three slots in the ring, as on mainnet and minimal.

The run is that of `twoThirds_of_leakRun`, with its steps between transitions for one validator.

At its start the cores of the previous, current and next epochs must be nested.

The writes at `e` and `e + 1` must leak, keep survivors without refill and keep the ring.

Then `C(e + 3) ⊆ C(e + 2) ⊆ C(e + 1)`, and the state at `e + 2` is nested.

Then at some transition no member of the next core is active two epochs on, before any refill.

Otherwise the cores of the last state are nested too.

The core read at the end is then part of each visited state's previous-epoch core. -/
theorem coreFrozen_of_leakRun (pq : .pq ≤ fork) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (slots : preset.ATTESTING_SET_EPOCHS = 3) {index : Nat} {key : Cryptography.Bls.BLSPubkey}
    {states slotted : Nat → BeaconState preset fork} {epochs : Nat}
    -- The run visits a state before each of its epoch transitions.
    (ends : ∀ t < epochs, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    -- The slot that leaves it leads to a second state.
    (epochSlot : ∀ t < epochs, advanceSlot config checks (states t) = .ok (slotted t))
    -- Steps that credit nothing to the validator then lead to the next visited state.
    (quiet : ∀ t < epochs,
      Relation.ReflTransGen (QuietStep config checks index key) (slotted t) (states (t + 1)))
    -- Each visited state leaks.
    (leak : ∀ t < epochs, isInInactivityLeak (states t) = .ok true)
    -- No slot that leaves one raises the finalized epoch.
    (stalled : ∀ t < epochs,
      (slotted t).finalizedCheckpoint.epoch ≤ (states t).finalizedCheckpoint.epoch)
    -- The cores are nested at the start.
    (start : CoreNested pq (states 0)) :
    -- Then at some transition no member of the next core is still active two epochs on.
    (∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
        w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
        getAttestingSet (states t) pq (w - 1) = .ok previous ∧
        ∀ index ∈ previous.core.data.toList, ∀ validator,
          (slotted t).validators.data[index.toNat]? = some validator →
            isActiveValidator validator w = false) ∨
      -- Or the cores of the last state are nested, and the last core is part of each earlier one.
      CoreNested pq (states epochs) ∧ ∃ final : AttestingSet preset,
        getAttestingSet (states epochs) pq (getCurrentEpoch (states epochs)) = .ok final ∧
        ∀ t ≤ epochs, ∃ previous : AttestingSet preset,
          getAttestingSet (states t) pq (getPreviousEpoch (states t)) = .ok previous ∧
          final.core.data.toList.Sublist previous.core.data.toList :=
  coreFrozen_of_kept pq lookahead slots ends epochSlot
    (fun t during => quietSteps_keepsSets pq (quiet t during)) leak stalled start

/-! ## Two thirds of the core -/

/-- A registry within its limit has positions that fit 64 bits. -/
theorem RegistryIndexable.of_within {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) : state.RegistryIndexable :=
  Nat.le_trans within (Nat.le_of_lt (UInt64.toNat_lt_size _))

/-- The assumptions of a leak run on its absent validators, from PQ.

They are those of `AbsentLeakRun`, less the premise that each absent validator is eligible.

Instead the cores are nested at the start, so an absent member of the last core is eligible.

`quiet` links the visited states for each absent validator, so an empty list links none. -/
structure AbsentCoreLeakRun (config : Config) (checks : SignatureChecks) (pq : .pq ≤ fork)
    (states slotted : Nat → BeaconState preset fork) (epochs threshold start : Nat)
    (absents : List Nat) (keys : Nat → Cryptography.Bls.BLSPubkey) : Prop where
  /-- The run visits a state before each of its epoch transitions. -/
  ends : ∀ t < epochs, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0
  /-- The slot that leaves each visited state leads to a second state. -/
  epochSlot : ∀ t < epochs, advanceSlot config checks (states t) = .ok (slotted t)
  /-- Steps that credit nothing to any absent validator then lead to the next visited state. -/
  quiet : ∀ j ∈ absents, ∀ t < epochs,
    Relation.ReflTransGen (QuietStep config checks j (keys j)) (slotted t) (states (t + 1))
  /-- The registry stays within its limit, up to the final state. -/
  within : ∀ t ≤ epochs, (states t).RegistryWithinLimit
  /-- At the start, the cores of the previous, current and next epochs are nested. -/
  nested : CoreNested pq (states 0)
  /-- No pending deposit carries the key of an absent validator. -/
  unnamed : ∀ j ∈ absents, ∀ t < epochs, ∀ electra : .pectra ≤ fork,
    ∀ deposit ∈ ((states t).pendingDeposits electra).data, validatorDepositRecordPubkey fork
      deposit.pubkey deposit.withdrawalCredentials ≠ keys j
  /-- No pending consolidation targets an absent validator. -/
  untargeted : ∀ t < epochs, ∀ electra : .pectra ≤ fork,
    ∀ consolidation ∈ ((states t).pendingConsolidations electra).data,
      consolidation.targetIndex.toNat ∉ absents
  /-- While the effective balance of one is above the threshold, it misses the target. -/
  missing : ∀ j ∈ absents, ∀ t < epochs, ∀ validator,
    (states t).validators.data[j]? = some validator →
      threshold < validator.effectiveBalance.toNat →
      ∀ flags, ((states t).previousEpochParticipation
        (Nat.le_trans (by decide) pq)).data[j]? = some flags →
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = false
  /-- Each one is in the registry at the start, with its key and a balance at most `start`.

  At the start its effective balance is a whole number of increments.

  Its balance is at most its effective balance plus the upward band, or that is at its cap. -/
  started : ∀ j ∈ absents, ∃ validator balance,
    (states 0).validators.data[j]? = some validator ∧ validator.pubkey = keys j ∧
    (states 0).balances.data[j]? = some balance ∧
    validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    (balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand ∨
      maxEffectiveBalanceAtFork preset fork validator ≤ validator.effectiveBalance) ∧
    balance.toNat ≤ start
  /-- The stored maximum of each one is a whole number of increments at the start. -/
  maxAligned : ∀ j ∈ absents, ∀ validator,
    (states 0).validators.data[j]? = some validator →
      validator.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0
  /-- The threshold is a whole number of increments. -/
  thresholdAligned : threshold % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0
  /-- With an increment, the threshold exceeds the downward band. -/
  wide : preset.downwardBand < threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  /-- The run lasts at least the number of epochs of the trace bound, from `start`. -/
  long : leakEpochs (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    config.INACTIVITY_SCORE_BIAS.toNat
    (config.INACTIVITY_SCORE_BIAS.toNat *
      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    (start + preset.downwardBand + 1 -
      (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ epochs

/-- **From PQ, a long leak brings each absent member of the core to the threshold.**

The member is in the core that the final state holds for its epoch or for the next one.

Or some visited state does not leak, finality rises, or a write leaves no survivor. -/
theorem core_effectiveBalance_le_of_leakRun (pq : .pq ≤ fork)
    -- Seeds are fixed one epoch ahead, and the ring holds three epochs.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (slots : preset.ATTESTING_SET_EPOCHS = 3)
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The score bias must be positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    -- The penalty quotient must be positive.
    (quotientPos : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- The activation balance is at most the compounding cap, as in mainnet and minimal.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The activation balance and caps are whole numbers of increments, as in mainnet and minimal.
    (aligned : MaxEffectiveBalancesAligned preset)
    {states slotted : Nat → BeaconState preset fork} {epochs threshold start : Nat}
    {absents : List Nat} {keys : Nat → Cryptography.Bls.BLSPubkey}
    -- The run meets the assumptions of a leak run on the absent validators and their keys.
    (run : AbsentCoreLeakRun config checks pq states slotted epochs threshold start absents
      keys) :
    -- Then some visited state does not leak, or the finalized epoch rises in the slot leaving it.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
    -- Or at some transition no member of the next epoch's core is still active two epochs on.
    (∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) pq (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false) ∨
    -- Otherwise take an absent validator in the core of the last epoch or of the one after it.
    ∀ j ∈ absents, ∀ {w : Epoch} {held : AttestingSet preset},
      w = getCurrentEpoch (states epochs) ∨ w = getCurrentEpoch (states epochs) + 1 →
      getAttestingSet (states epochs) pq w = .ok held → j.toUInt64 ∈ held.core.data.toList →
      ∀ inside : j < (states epochs).validators.data.size,
        -- Its effective balance is at most the threshold.
        (states epochs).validators.data[j].effectiveBalance.toNat ≤ threshold := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  by_cases stopped : ∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch
  · exact .inl stopped
  refine .inr (or_iff_not_imp_left.mpr fun emptied j member w held near heldOk inCore => ?_)
  have going := stopped
  simp only [not_exists, not_and, not_or, ne_eq, not_not, UInt64.not_lt] at going
  -- The frozen core makes the absent member eligible in every epoch of the run.
  obtain ⟨⟨_, current, next, -, currentOk, nextOk, nextSub, -⟩, last, lastOk, chain⟩ :=
    (coreFrozen_of_leakRun pq lookahead slots run.ends run.epochSlot (run.quiet j member)
      (fun t during => (going t during).1) (fun t during => (going t during).2)
      run.nested).resolve_left emptied
  have inLast : j.toUInt64 ∈ last.core.data.toList := by
    rcases near with rfl | rfl
    · rw [heldOk, Except.ok.injEq] at lastOk
      exact lastOk ▸ inCore
    · rw [heldOk, Except.ok.injEq] at nextOk
      rw [currentOk, Except.ok.injEq] at lastOk
      exact lastOk ▸ nextSub.subset (nextOk ▸ inCore)
  -- So the run is a leak run on this one validator.
  exact (absents_effectiveBalance_le_of_leakRun altair apart bands biasPos quotientPos compounding
    aligned (absents := [j]) (keys := keys)
    { ends := run.ends
      epochSlot := run.epochSlot
      within := run.within
      thresholdAligned := run.thresholdAligned
      wide := run.wide
      long := run.long
      quiet := by simpa using run.quiet j member
      unnamed := by simpa using run.unnamed j member
      untargeted := fun t during electra consolidation listed same =>
        run.untargeted t during electra consolidation listed
          (List.mem_singleton.mp same ▸ member)
      started := by simpa using run.started j member
      maxAligned := fun _ => by simpa using run.maxAligned j member
      absent := by
        intro i same t during validator found above
        obtain rfl := List.mem_singleton.mp same
        obtain ⟨previous, previousOk, sub⟩ := chain t (Nat.le_of_lt during)
        exact ⟨eligibleAtPosition_of_mem_core pq
          (RegistryIndexable.of_within (run.within t (Nat.le_of_lt during))) previousOk
          (Array.getElem?_eq_some_iff.mp found).1 (sub.subset inLast) validator,
          run.missing i member t during validator found above⟩ }).resolve_left stopped
    j (List.mem_singleton.mpr rfl)

/-- From PQ, the voters hold two thirds of the core's stake when the absent stake is small.

Each member of the current core must be a voter or an absent validator.

Each absent validator has an effective balance at most a threshold.

Twice their number times the threshold must be at most the balance of the voters.

Twice the total core balance is then at most three times the balance of the voters. -/
theorem twoThirds_of_coreBalance_le (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {voters : List ValidatorIndex} {absents : List Nat} {threshold : Nat}
    {total voterTotal : Gwei} {current : AttestingSet preset}
    -- The registry must stay within its limit, so that each position is its own index.
    (within : state.RegistryWithinLimit)
    (held : getAttestingSet state pq (getCurrentEpoch state) = .ok current)
    (coreTotal : getTotalCoreBalance state pq = .ok total)
    (voting : getTotalBalance state voters = .ok voterTotal)
    -- Each member of the current core is a voter or an absent validator.
    (covered : ∀ index ∈ current.core.data.toList, index ∈ voters ∨ index.toNat ∈ absents)
    -- Each absent validator has an effective balance at most a threshold.
    (low : ∀ j ∈ absents, ∀ inside : j < state.validators.data.size,
      state.validators.data[j].effectiveBalance.toNat ≤ threshold)
    -- Their number times twice the threshold is at most the balance of the voters.
    (strong : 2 * absents.length * threshold ≤ voterTotal.toNat) :
    2 * total.toNat ≤ 3 * voterTotal.toNat := by
  classical
  unfold getTotalCoreBalance at coreTotal
  rw [held] at coreTotal
  change getTotalBalance state current.core.data.toList = .ok total at coreTotal
  obtain ⟨inRange, -, coreEq⟩ := getTotalBalance_ok_iff_stake.mp coreTotal
  obtain ⟨-, -, voterEq⟩ := getTotalBalance_ok_iff_stake.mp voting
  set weight : ValidatorIndex → ℕ := fun index => balanceAt state index.toNat with hweight
  set absentSet : Finset ValidatorIndex :=
    ((absents.filter (· < state.validators.data.size)).toFinset).image Nat.toUInt64 with habsent
  have subset : current.core.data.toList.toFinset ⊆ voters.toFinset ∪ absentSet := by
    intro index listed
    have member := List.mem_toFinset.mp listed
    have lt := inRange index member
    rcases covered index member with voter | absent
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr voter)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨index.toNat, ?_, by simp⟩)
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨absent, by simpa using lt⟩)
  -- The absent stake is at most the number of absent validators times the threshold.
  have absentLe : stake weight absentSet ≤ absents.length * threshold := by
    refine (Finset.sum_le_card_nsmul absentSet weight threshold fun index member => ?_).trans ?_
    · obtain ⟨j, listed, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨absent, lt⟩ := List.mem_filter.mp (List.mem_toFinset.mp listed)
      have lt : j < state.validators.data.size := by simpa using lt
      simp only [hweight, toNat_toUInt64_of_lt within lt, balanceAt,
        Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
      exact low j absent lt
    · refine Nat.mul_le_mul_right _ ((Finset.card_image_le).trans ?_)
      exact (List.toFinset_card_le _).trans (List.length_filter_le _ _)
  -- The core stake is at most the stake of the voters plus the absent stake.
  have bound : stake weight current.core.data.toList.toFinset ≤
      stake weight voters.toFinset + absents.length * threshold :=
    (stake_mono subset).trans ((stake_union_le _ _).trans (Nat.add_le_add_left absentLe _))
  rw [Nat.mul_assoc] at strong
  rw [coreEq]
  rw [voterEq] at strong ⊢
  simp only [Nat.max_def] at strong ⊢
  split_ifs at strong ⊢ <;> omega

/-- From PQ, the stake lemma of a leak run.

It stops, advances finality, leaves no survivor at some write, or gives the voters two thirds.

The voters are any list, and their balance is read in the final state.

`twoThirds_of_coreTarget_leakRun` ties them to the core target balance.

Take `MIN_SEED_LOOKAHEAD = 1` and three slots in the ring, as on mainnet and minimal.

The run and the absent validators are those of `twoThirds_of_leakRun`, with these changes:
- At the start the previous, current and next cores are nested (`CoreNested`).
  The writes at `e` and `e + 1` must leak, keep survivors without refill and keep the ring.
- The absent validators are members of the core read at the end.
  Their eligibility then follows from the frozen core (`coreFrozen_of_leakRun`).
  It is not assumed.
- Each member of the core read at the end is a voter or an absent validator.
  Validators outside the core need not be either: justification does not read them.
- The total is that of the core, `getTotalCoreBalance`, which justification reads.

A slashed member stays in the core until its exit epoch, and in its total.

It counts among the absent validators only when it meets `missing`, a clear target bit.

A member that voted and was then slashed keeps its bit.

It fails `missing` if that bit is read above the threshold before the end.

The voters are meant to be the core's unslashed members with the previous epoch's target flag.

Their balance is then at most the core target balance. Any list works.

The run lasts at least the epochs of the trace bound.

On mainnet those are `leakEpochs_mainnet_half` and `leakEpochs_mainnet_third`. -/
theorem twoThirds_of_leakRun_core (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (slots : preset.ATTESTING_SET_EPOCHS = 3)
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The score bias and the penalty quotient must be positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    (quotientPos : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- The activation balance is at most the compounding cap, as in mainnet and minimal.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The activation balance and caps are whole numbers of increments, as in mainnet and minimal.
    (aligned : MaxEffectiveBalancesAligned preset)
    {states slotted : Nat → BeaconState preset fork} {epochs threshold start : Nat}
    {voters : List ValidatorIndex} {absents : List Nat}
    {keys : Nat → Cryptography.Bls.BLSPubkey} {total voterTotal : Gwei}
    -- The run visits a state before each of its epoch transitions.
    (ends : ∀ t < epochs, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    (epochSlot : ∀ t < epochs, advanceSlot config checks (states t) = .ok (slotted t))
    -- Steps that credit nothing to any absent validator then lead to the next visited state.
    (quiet : ∀ j ∈ absents, ∀ t < epochs,
      Relation.ReflTransGen (QuietStep config checks j (keys j)) (slotted t) (states (t + 1)))
    -- The registry stays within its limit, up to the final state.
    (within : ∀ t ≤ epochs, (states t).RegistryWithinLimit)
    -- At the start, the cores of the previous, current and next epochs are nested.
    (nested : CoreNested pq (states 0))
    -- No pending deposit carries the key of an absent validator.
    --
    -- No pending consolidation targets one.
    (unnamed : ∀ j ∈ absents, ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ deposit ∈ ((states t).pendingDeposits electra).data, validatorDepositRecordPubkey fork
        deposit.pubkey deposit.withdrawalCredentials ≠ keys j)
    (untargeted : ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ ((states t).pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ∉ absents)
    -- While the effective balance of one is above the threshold, it misses the target.
    (missing : ∀ j ∈ absents, ∀ t < epochs, ∀ validator,
      (states t).validators.data[j]? = some validator →
        threshold < validator.effectiveBalance.toNat →
        ∀ flags, ((states t).previousEpochParticipation
          (Nat.le_trans (by decide) pq)).data[j]? = some flags →
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = false)
    -- Each one is in the registry at the start, with its key and a balance at most a common limit.
    (started : ∀ j ∈ absents, ∃ validator balance,
      (states 0).validators.data[j]? = some validator ∧ validator.pubkey = keys j ∧
      (states 0).balances.data[j]? = some balance ∧
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      (balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand ∨
        maxEffectiveBalanceAtFork preset fork validator ≤ validator.effectiveBalance) ∧
      balance.toNat ≤ start)
    -- The stored maximum of each one is a whole number of increments at the start.
    (maxAligned : ∀ j ∈ absents, ∀ validator,
      (states 0).validators.data[j]? = some validator →
        validator.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    -- The threshold is a whole number of increments.
    --
    -- With an increment, the threshold exceeds the downward band.
    (thresholdAligned : threshold % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (wide : preset.downwardBand < threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- In the final state, the core total and the voters' balance.
    (coreTotal : getTotalCoreBalance (states epochs) pq = .ok total)
    (voting : getTotalBalance (states epochs) voters = .ok voterTotal)
    -- Each member of the final core is a voter or an absent validator.
    --
    -- Each absent validator is a member of it.
    (covered : ∀ final, getAttestingSet (states epochs) pq (getCurrentEpoch (states epochs)) =
      .ok final → (∀ index ∈ final.core.data.toList, index ∈ voters ∨ index.toNat ∈ absents) ∧
        ∀ j ∈ absents, j.toUInt64 ∈ final.core.data.toList)
    -- Twice the number of absent validators times the threshold is at most the voters' balance.
    (strong : 2 * absents.length * threshold ≤ voterTotal.toNat)
    -- The run lasts at least the number of epochs of the trace bound, from that common limit.
    (long : leakEpochs (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      config.INACTIVITY_SCORE_BIAS.toNat
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
      (start + preset.downwardBand + 1 -
        (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ epochs) :
    -- Then some visited state does not leak, or the finalized epoch rises in the slot leaving it.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
    -- Or at some transition no member of the next epoch's core is still active two epochs on.
    (∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) pq (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false) ∨
    -- Otherwise twice the core's total is at most three times the balance of the voters.
      2 * total.toNat ≤ 3 * voterTotal.toNat := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  by_cases stopped : ∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch
  · exact .inl stopped
  simp only [not_exists, not_and, not_or, ne_eq, not_not, UInt64.not_lt] at stopped
  have leak : ∀ t < epochs, isInInactivityLeak (states t) = .ok true :=
    fun t during => (stopped t during).1
  have stalled : ∀ t < epochs,
      (slotted t).finalizedCheckpoint.epoch ≤ (states t).finalizedCheckpoint.epoch :=
    fun t during => (stopped t during).2
  by_cases emptied : ∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) pq (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false
  · exact .inr (.inl emptied)
  refine .inr (.inr ?_)
  -- The final core is read, and each absent validator is in it.
  obtain ⟨final, finalOk⟩ : ∃ final, getAttestingSet (states epochs) pq
      (getCurrentEpoch (states epochs)) = .ok final := by
    unfold getTotalCoreBalance at coreTotal
    cases h : getAttestingSet (states epochs) pq (getCurrentEpoch (states epochs)) with
    | error e => rw [h] at coreTotal; cases coreTotal
    | ok final => exact ⟨final, rfl⟩
  obtain ⟨coveredFinal, inFinal⟩ := covered final finalOk
  refine twoThirds_of_coreBalance_le pq (within epochs (Nat.le_refl _)) finalOk coreTotal voting
    coveredFinal (fun j member inside => ?_) strong
  -- The leak run brings each absent member of the core to the threshold.
  have run : AbsentCoreLeakRun config checks pq states slotted epochs threshold start absents
      keys := ⟨ends, epochSlot, quiet, within, nested, unnamed, untargeted, missing, started,
        maxAligned, thresholdAligned, wide, long⟩
  rcases core_effectiveBalance_le_of_leakRun pq lookahead slots apart bands biasPos quotientPos
    compounding aligned run with ⟨t, during, stop⟩ | stop | low
  · rcases stop with notLeak | rose
    · exact absurd (leak t during) notLeak
    · exact absurd rose (UInt64.not_lt.mpr (stalled t during))
  · exact absurd stop emptied
  · exact low j member (.inl rfl) finalOk (inFinal j member) inside

/-! ## Recovery of the core's target votes -/

/-- From PQ, a leak restores two thirds of the core's stake to its online target voters.

Their stake is read at the start.

This is the recovery statement.

Take `MIN_SEED_LOOKAHEAD = 1` and three slots in the ring, as on mainnet and minimal.

At the start the previous, current and next cores are nested (`CoreNested`).

Every member of the start's previous-epoch core is online or offline.

- The online members are distinct and there is at least one.
  Along the run each keeps its stake, as `effectiveBalance_ge_of_voterRun` requires.
  In the final state each is in the previous epoch's core and among its unslashed target voters.
  Their stake at the start is at most their effective balances and rounded capped balances.
- The offline members meet the trace bound's conditions above the threshold.
  They are those of `twoThirds_of_leakRun_core`.
- Twice the offline count times the threshold is at most the online stake at the start.

The absent members are the offline members that survive in the final core.

An offline member that leaves the core before the end needs no condition at the end.

Then some visited state stops leaking or sees finality rise.

Or at some transition no member of the next epoch's core is still active two epochs on.

That is the core emptying at that write, before any refill.

Otherwise twice the final core's total is at most three times the previous core target balance.

Justification compares those two. -/
theorem twoThirds_of_coreTarget_leakRun (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (slots : preset.ATTESTING_SET_EPOCHS = 3)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (bands : preset.IncrementWithinUpwardBand)
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    (quotientPos : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- The activation balance is at most the compounding cap, as in mainnet and minimal.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The activation balance and caps are whole numbers of increments, as in mainnet and minimal.
    (aligned : MaxEffectiveBalancesAligned preset)
    {states slotted : Nat → BeaconState preset fork} {epochs threshold start : Nat}
    {online : List ValidatorIndex} {offline : List Nat}
    {keys : Nat → Cryptography.Bls.BLSPubkey}
    {voterKeys : ValidatorIndex → Cryptography.Bls.BLSPubkey} {stake : ValidatorIndex → Nat}
    {startSet : AttestingSet preset} {total target : Gwei}
    -- The run visits a state before each of its epoch transitions.
    (ends : ∀ t < epochs, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    (epochSlot : ∀ t < epochs, advanceSlot config checks (states t) = .ok (slotted t))
    (within : ∀ t ≤ epochs, (states t).RegistryWithinLimit)
    -- At the start, the cores of the previous, current and next epochs are nested.
    (nested : CoreNested pq (states 0))
    -- Every member of the start's previous-epoch core is online or offline.
    (startOk : getAttestingSet (states 0) pq (getPreviousEpoch (states 0)) = .ok startSet)
    (split : ∀ v ∈ startSet.core.data.toList, v ∈ online ∨ v.toNat ∈ offline)
    -- The offline members, as in `twoThirds_of_leakRun_core`.
    (quiet : ∀ j ∈ offline, ∀ t < epochs,
      Relation.ReflTransGen (QuietStep config checks j (keys j)) (slotted t) (states (t + 1)))
    (unnamed : ∀ j ∈ offline, ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ deposit ∈ ((states t).pendingDeposits electra).data, validatorDepositRecordPubkey fork
        deposit.pubkey deposit.withdrawalCredentials ≠ keys j)
    (untargeted : ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ ((states t).pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ∉ offline)
    (missing : ∀ j ∈ offline, ∀ t < epochs, ∀ validator,
      (states t).validators.data[j]? = some validator →
        threshold < validator.effectiveBalance.toNat →
        ∀ flags, ((states t).previousEpochParticipation
          (Nat.le_trans (by decide) pq)).data[j]? = some flags →
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = false)
    (started : ∀ j ∈ offline, ∃ validator balance,
      (states 0).validators.data[j]? = some validator ∧ validator.pubkey = keys j ∧
      (states 0).balances.data[j]? = some balance ∧
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      (balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand ∨
        maxEffectiveBalanceAtFork preset fork validator ≤ validator.effectiveBalance) ∧
      balance.toNat ≤ start)
    -- The stored maximum of each one is a whole number of increments at the start.
    (maxAligned : ∀ j ∈ offline, ∀ validator,
      (states 0).validators.data[j]? = some validator →
        validator.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (thresholdAligned : threshold % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (wide : preset.downwardBand < threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The online members, as in `twoThirds_of_leakRun_start`.
    (someOnline : online ≠ [])
    (distinct : online.Nodup)
    (steady : ∀ v ∈ online, ∀ t < epochs,
      Relation.ReflTransGen (VoterStep config checks v.toNat (voterKeys v)) (slotted t)
        (states (t + 1)))
    (unslashed : ∀ v ∈ online, ∀ t < epochs, ∀ validator,
      (states t).validators.data[v.toNat]? = some validator → validator.slashed = false)
    (voted : ∀ v ∈ online, ∀ t < epochs, ∀ validator,
      (states t).validators.data[v.toNat]? = some validator →
        eligibleAtPosition (states t) validator v.toNat = true →
        ∃ flags, ((states t).previousEpochParticipation
          (Nat.le_trans (by decide) pq)).data[v.toNat]? = some flags ∧
          hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    (unsourced : ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ ((states t).pendingConsolidations electra).data,
        consolidation.sourceIndex ∉ online)
    (voterStarted : ∀ v ∈ online, ∃ validator balance,
      (states 0).validators.data[v.toNat]? = some validator ∧ validator.pubkey = voterKeys v ∧
      (states 0).balances.data[v.toNat]? = some balance ∧
      stake v ≤ min validator.effectiveBalance.toNat
        (cappedFloor preset (maxEffectiveBalanceAtFork preset fork validator) balance))
    -- In the final state each online member is in the previous epoch's core and voted its target.
    (stays : ∀ final, getAttestingSet (states epochs) pq (getPreviousEpoch (states epochs)) =
      .ok final → ∀ v ∈ online, v ∈ final.core.data.toList)
    (votes : ∀ participants, getUnslashedParticipatingIndices (states epochs)
      (Nat.le_trans (by decide) pq) TIMELY_TARGET_FLAG_INDEX (getPreviousEpoch (states epochs)) =
        .ok participants → ∀ v ∈ online, v ∈ participants)
    -- The start's online stake is at least twice the threshold per offline member.
    (strong : 2 * offline.length * threshold ≤ (online.map stake).sum)
    -- In the final state, the core's total and its target balance of the previous epoch.
    (coreTotal : getTotalCoreBalance (states epochs) pq = .ok total)
    (targetOk : getCoreTargetBalance (states epochs) pq (getPreviousEpoch (states epochs)) =
      .ok target)
    (long : leakEpochs (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      config.INACTIVITY_SCORE_BIAS.toNat
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
      (start + preset.downwardBand + 1 -
        (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ epochs) :
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
    (∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) pq (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false) ∨
      2 * total.toNat ≤ 3 * target.toNat := by
  classical
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  by_cases stopped : ∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch
  · exact .inl stopped
  simp only [not_exists, not_and, not_or, ne_eq, not_not, UInt64.not_lt] at stopped
  have leak : ∀ t < epochs, isInInactivityLeak (states t) = .ok true :=
    fun t during => (stopped t during).1
  have stalled : ∀ t < epochs,
      (slotted t).finalizedCheckpoint.epoch ≤ (states t).finalizedCheckpoint.epoch :=
    fun t during => (stopped t during).2
  by_cases emptied : ∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) pq (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false
  · exact .inr (.inl emptied)
  refine .inr (.inr ?_)
  -- The steps of one online member keep the ring, so the core freezes.
  obtain ⟨first, rest, listed⟩ := List.exists_cons_of_ne_nil someOnline
  have firstOnline : first ∈ online := listed ▸ List.mem_cons_self
  obtain ⟨-, last, lastOk, chain⟩ := (coreFrozen_of_kept pq lookahead slots ends epochSlot
    (fun t during => voterSteps_keepsSets pq (steady first firstOnline t during)) leak stalled
    nested).resolve_left emptied
  -- The core target balance reads the previous epoch's participants in its core.
  unfold getCoreTargetBalance at targetOk
  obtain ⟨participants, participantsOk, targetOk⟩ := bind_ok_iff.mp targetOk
  obtain ⟨previousSet, previousOk, voting⟩ := bind_ok_iff.mp targetOk
  set voters := participants.filter (previousSet.core.data.contains ·) with hvoters
  -- The absent members are the offline members that survive in the final core.
  set absents := offline.filter (fun j => decide (j.toUInt64 ∈ last.core.data.toList))
    with habsents
  have inAbsents : ∀ j, j ∈ absents ↔ j ∈ offline ∧ j.toUInt64 ∈ last.core.data.toList := by
    intro j
    simp [habsents, List.mem_filter]
  -- Each online member is among the voters.
  have onlineVoters : ∀ v ∈ online, v ∈ voters := by
    intro v member
    refine List.mem_filter.mpr ⟨votes participants participantsOk v member, ?_⟩
    simpa using stays previousSet previousOk v member
  -- The online stake at the start is at most the core target balance at the end.
  have summed : (online.map stake).sum ≤ target.toNat := by
    have each : ∀ v ∈ online, stake v ≤ balanceAt (states epochs) v.toNat := by
      intro v member
      obtain ⟨validator, balance, found, keyed, held, low⟩ := voterStarted v member
      obtain ⟨now, atNow, high⟩ := effectiveBalance_ge_of_voterRun_of_bands altair
        (fun _ => bands) ends epochSlot (steady v member)
        (fun t during => within t (Nat.le_of_lt during)) leak stalled (unslashed v member)
        (voted v member)
        (fun t during electra consolidation listed same => unsourced t during electra
          consolidation listed (UInt64.toNat_inj.mp same ▸ member))
        found keyed held
      simp only [balanceAt, atNow, Option.map_some, Option.getD_some]
      omega
    obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp voting
    rw [totalEq]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    calc (online.map stake).sum
        ≤ (online.map fun v => balanceAt (states epochs) v.toNat).sum := List.sum_le_sum each
      _ = Models.stake (fun index => balanceAt (states epochs) index.toNat) online.toFinset := by
        rw [Models.stake, List.sum_toFinset _ distinct]
      _ ≤ Models.stake (fun index => balanceAt (states epochs) index.toNat) voters.toFinset :=
        Models.stake_mono fun v listed =>
          List.mem_toFinset.mpr (onlineVoters v (List.mem_toFinset.mp listed))
  -- The final core is part of the previous epoch's core at the start and at the end.
  obtain ⟨startPrevious, startPreviousOk, startSub⟩ := chain 0 (Nat.zero_le _)
  rw [startOk, Except.ok.injEq] at startPreviousOk
  subst startPreviousOk
  have result := twoThirds_of_leakRun_core pq lookahead slots apart bands biasPos quotientPos
      compounding aligned ends epochSlot (absents := absents) (voters := voters)
      (fun j member => quiet j ((inAbsents j).mp member).1) within nested
      (fun j member => unnamed j ((inAbsents j).mp member).1)
      (fun t during electra consolidation listed inside =>
        untargeted t during electra consolidation listed ((inAbsents _).mp inside).1)
      (fun j member => missing j ((inAbsents j).mp member).1)
      (fun j member => started j ((inAbsents j).mp member).1)
      (fun j member => maxAligned j ((inAbsents j).mp member).1)
      thresholdAligned wide coreTotal voting
      (fun final finalOk => by
        rw [lastOk, Except.ok.injEq] at finalOk
        subst finalOk
        refine ⟨fun v member => ?_, fun j member => ((inAbsents j).mp member).2⟩
        rcases split v (startSub.subset member) with on | off
        · exact .inl (onlineVoters v on)
        · exact .inr ((inAbsents _).mpr ⟨off, by simpa using member⟩))
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (List.length_filter_le _ _))) (Nat.le_trans strong summed))
      long
  rcases result with ⟨t, during, stop⟩ | stop | done
  · rcases stop with notLeak | rose
    · exact absurd (leak t during) notLeak
    · exact absurd (stalled t during) (UInt64.not_le.mpr rose)
  · exact absurd stop emptied
  · exact done

/-! ## The orbit: an ineligible validator keeps its score and its reward balance -/

/-- From PQ, an ineligible validator keeps its score in the inactivity updates.

It keeps its balance in the rewards and penalties; other stages of the epoch can change it.

A validator outside the previous attesting set is ineligible, unless it is slashed.

A slashed one stays eligible while `previous + 1 < withdrawable`.

So an unslashed offline validator outside the core gains the bias only after a drawn epoch.

It pays the inactivity penalty only then too.

The orbit never enters the justification test, which reads the core. -/
theorem untouched_of_not_eligible (pq : .pq ≤ fork) {state scored paid : BeaconState preset fork}
    (indexable : state.RegistryIndexable) {i : Nat} (inside : i < state.validators.data.size)
    (ineligible : eligibleAtPosition state state.validators.data[i] i = false)
    (updated : processInactivityUpdates config state (Nat.le_trans (by decide) pq) = .ok scored)
    (rewarded : processRewardsAndPenalties config state = .ok paid) :
    (scored.inactivityScores (Nat.le_trans (by decide) pq)).data[i]? =
        (state.inactivityScores (Nat.le_trans (by decide) pq)).data[i]? ∧
      ∀ b, state.balances.data[i]? = some b → paid.balances.data[i]? = some b := by
  refine ⟨?_, ?_⟩
  · by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
    · rw [processInactivityUpdates_genesis _ genesis, Except.ok.injEq] at updated
      rw [updated]
    obtain ⟨eligible, listed, others, -⟩ := processInactivityUpdates_scores genesis updated
    refine others i fun index member same => ?_
    have := ((getEligibleValidatorIndices_ok listed).2 i inside).mp ⟨index, member, same⟩
    rw [ineligible] at this
    cases this
  · intro b read
    exact processRewardsAndPenalties_balance_of_ineligible_pq pq indexable rewarded inside
      ineligible read

/-! ## The mainnet figures, as facts of the mainnet preset

They read the constants of `Preset.mainnet` and `Config.mainnet` at PQ, not a run.

In these examples every member holds 2,048 ETH, below Izar's maximum of 8,192 ETH.

Absent members start at that balance, with a score of zero.

With a share `f` online, the threshold is `2048 · f / (2 - 2f)` ETH.

That is 1,024 ETH from one half online and 512 ETH from one third.

PQ-FORK gives the exact discrete trajectory, 4,820 and 6,817 epochs, as computed estimates. -/

/-- From one half of the core online, the trace bound takes at most 5,789 epochs, about 25.7 days.

The absent members fall from 2,048 ETH to 1,024 ETH. -/
theorem leakEpochs_mainnet_half :
    leakEpochs (1024 * 10 ^ 9 + Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat)
      Config.mainnet.INACTIVITY_SCORE_BIAS.toNat
      (Config.mainnet.INACTIVITY_SCORE_BIAS.toNat *
        (parameters Preset.mainnet .pq).INACTIVITY_PENALTY_QUOTIENT.toNat)
      (Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + Preset.mainnet.downwardBand + 1 -
        (1024 * 10 ^ 9 + Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat)) = 5789 := by
  decide +kernel

/-- From one third of the core online, the trace bound takes at most 10,022 epochs, 44.5 days.

The absent members fall from 2,048 ETH to 512 ETH. -/
theorem leakEpochs_mainnet_third :
    leakEpochs (512 * 10 ^ 9 + Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat)
      Config.mainnet.INACTIVITY_SCORE_BIAS.toNat
      (Config.mainnet.INACTIVITY_SCORE_BIAS.toNat *
        (parameters Preset.mainnet .pq).INACTIVITY_PENALTY_QUOTIENT.toNat)
      (Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + Preset.mainnet.downwardBand + 1 -
        (512 * 10 ^ 9 + Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat)) = 10022 := by
  decide +kernel

/-- On mainnet the two thresholds are whole numbers of increments, above the downward band. -/
theorem leakThresholds_mainnet :
    (1024 * 10 ^ 9) % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 ∧
      (512 * 10 ^ 9) % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 ∧
      Preset.mainnet.downwardBand < 512 * 10 ^ 9 + Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat
      := by
  decide +kernel

end EthLib.Consensus
