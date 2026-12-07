module

public import EthLib.Consensus.BeaconApi.ChainEvents
public import EthLib.Consensus.Proofs.BeaconApi.Duties
public import EthLib.Consensus.Proofs.ForkChoice.Network

/-!
# Proofs: the events of the fork choice

A head event names the head of the store after the change, with the status of its payload.

Its two dependent roots are those that the attester duties give for its epoch and the next one.

So a validator client can compare them to know when its duties change.

A finalized event comes exactly when the finalized checkpoint changes.

Each handler of the fork choice keeps the finalized checkpoint or moves it to a greater epoch.

When the stores are so related, the epoch of a finalized event is above the one before.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Fork} {optimistic : OptimisticStore preset fork}

/-- The root without a lag for an epoch is the root with a lag of one for the next epoch.

The next epoch must fit in 64 bits. -/
theorem dependentRoot_succ_of_ok {state : BeaconState preset fork} {epoch : Epoch}
    {genesisRoot root : Root} (room : epoch.toNat + 1 < 2 ^ 64)
    (read : dependentRoot state 0 epoch genesisRoot = .ok root) :
    dependentRoot state 1 (epoch + 1) genesisRoot = .ok root := by
  have next : (epoch + 1).toNat = epoch.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  have back : epoch + 1 - (1 : Nat).toUInt64 = epoch := by simp
  have same : epoch - (0 : Nat).toUInt64 = epoch := by simp
  have lagged : ¬epoch.toNat + 1 < 1 := by omega
  unfold dependentRoot at read ⊢
  simp only [next, back, same, lagged, Nat.not_lt_zero, ite_false] at read ⊢
  rcases start : computeStartSlotAtEpoch preset epoch with _ | first <;>
    simp only [start, Except.mapError, bind, Except.bind, pure, Except.pure,
      reduceCtorEq] at read ⊢
  by_cases zero : first = 0
  · simp only [zero, ite_true] at read ⊢
    exact read
  · simp only [zero, ite_false] at read ⊢
    rcases found : getBlockRootAtSlot state (first - 1) with _ | value <;>
      simp only [found, reduceCtorEq] at read ⊢
    exact read

/-- Each kind of event comes exactly when its trigger holds, as read from the two heads.

A head event needs a change of the head.

A reorganization needs it too, with an old head block that is no ancestor of the new head.

A finalized event needs a change of the finalized checkpoint.
-/
private theorem chainEvents_triggers {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent} {old new : ForkChoiceNode}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    (oldHead : before.getHead config = .ok old) (newHead : after.getHead config = .ok new) :
    ((∃ event, .head event ∈ events) ↔ headChanged old new = true) ∧
    ((∃ event, .chainReorg event ∈ events) ↔
      headChanged old new = true ∧ after.isAncestor new ⟨old.root, .pending⟩ = .ok false) ∧
    ((∃ event, .finalizedCheckpoint event ∈ events) ↔
      before.finalizedCheckpoint ≠ after.finalizedCheckpoint) := by
  unfold chainEvents at made
  simp only [oldHead, newHead, Except.mapError, bind, Except.bind, pure, Except.pure] at made
  -- The old head block is read first, whatever the stages that follow.
  rcases oldBlock : before.block old.root with _ | block <;>
    simp only [oldBlock, reduceCtorEq] at made
  -- Stage 1: a head event, when the head changed.
  --
  -- The ancestor is read only in this case, so no read is assumed to succeed when it did not.
  by_cases moved : headChanged old new = true
  on_goal 2 => simp only [moved, Bool.false_eq_true, ite_false] at made
  on_goal 1 =>
    simp only [moved, ite_true] at made
    rcases headRead : headEvent after optimistic genesisRoot block.slot new with _ | head <;>
      simp only [headRead, reduceCtorEq] at made
    -- Stage 2: a reorganization, when the old head block is not an ancestor of the new head.
    rcases ancestor : after.isAncestor new ⟨old.root, .pending⟩ with _ | _ | _ <;>
      simp only [ancestor, reduceCtorEq, Bool.false_eq_true, ite_true, ite_false] at made
    on_goal 1 =>
      rcases newBlock : after.block new.root with _ | newBlock <;>
        simp only [newBlock, reduceCtorEq] at made
      rcases common : commonAncestorSlot after ⟨new.root, .pending⟩ (block.slot.toNat + 1)
          old.root with _ | forkSlot <;>
        simp only [common, reduceCtorEq] at made
  -- Stage 3: a finalized event, when the finalized checkpoint changed.
  all_goals
    by_cases kept : before.finalizedCheckpoint = after.finalizedCheckpoint
    on_goal 1 => simp only [ne_eq, kept, not_true_eq_false, ite_false] at made
    on_goal 2 =>
      rcases finalBlock : after.block after.finalizedCheckpoint.root with _ | final <;>
        simp only [ne_eq, kept, not_false_eq_true, ite_true, finalBlock, reduceCtorEq] at made
  -- Each leaf has its list of events, in which the three conditions are read off.
  all_goals
    cases made
    simp [moved, kept]

/-- What the events of a change of the fork choice carry, from the two heads of the stores.

A head event is that of the head after the change, for the slot of some earlier head.

A reorganization names the new head and its optimistic flag.

A finalized event names the finalized checkpoint after the change and its optimistic flag.
-/
private theorem chainEvents_payloads {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events) :
    ∃ old new, before.getHead config = .ok old ∧ after.getHead config = .ok new ∧
      (∀ e, .head e ∈ events →
        ∃ previous, headEvent after optimistic genesisRoot previous new = .ok e) ∧
      (∀ e, .chainReorg e ∈ events →
        e.newHeadBlock = new.root ∧
          e.executionOptimistic = isNodeExecutionOptimistic optimistic new) ∧
      (∀ e, .finalizedCheckpoint e ∈ events →
        e.block = after.finalizedCheckpoint.root ∧ e.epoch = after.finalizedCheckpoint.epoch ∧
          e.executionOptimistic =
            isExecutionOptimistic optimistic after.finalizedCheckpoint.root) := by
  unfold chainEvents at made
  rcases oldRead : before.getHead config with _ | old <;>
    rcases newRead : after.getHead config with _ | new <;>
    simp only [oldRead, newRead, Except.mapError, bind, Except.bind, pure, Except.pure,
      reduceCtorEq] at made
  refine ⟨old, new, rfl, rfl, ?_⟩
  -- The same walk as in `chainEvents_triggers`, with the events of each leaf as the target.
  rcases oldBlock : before.block old.root with _ | block <;>
    simp only [oldBlock, reduceCtorEq] at made
  by_cases moved : headChanged old new = true
  on_goal 2 => simp only [moved, Bool.false_eq_true, ite_false] at made
  on_goal 1 =>
    simp only [moved, ite_true] at made
    rcases headRead : headEvent after optimistic genesisRoot block.slot new with _ | head <;>
      simp only [headRead, reduceCtorEq] at made
    rcases ancestor : after.isAncestor new ⟨old.root, .pending⟩ with _ | _ | _ <;>
      simp only [ancestor, reduceCtorEq, Bool.false_eq_true, ite_true, ite_false] at made
    on_goal 1 =>
      rcases newBlock : after.block new.root with _ | newBlock <;>
        simp only [newBlock, reduceCtorEq] at made
      rcases common : commonAncestorSlot after ⟨new.root, .pending⟩ (block.slot.toNat + 1)
          old.root with _ | forkSlot <;>
        simp only [common, reduceCtorEq] at made
  all_goals
    by_cases kept : before.finalizedCheckpoint = after.finalizedCheckpoint
    on_goal 1 => simp only [ne_eq, kept, not_true_eq_false, ite_false] at made
    on_goal 2 =>
      rcases finalBlock : after.block after.finalizedCheckpoint.root with _ | final <;>
        simp only [ne_eq, kept, not_false_eq_true, ite_true, finalBlock, reduceCtorEq] at made
  -- The fields of the reorganization and of the finalized event are those the stage wrote.
  all_goals
    cases made
    simp
  -- Only the head event is left, and it was read for the slot of the old head block.
  all_goals exact ⟨block.slot, headRead⟩

/-- A head event of a change of the fork choice is that of the head of the store after it. -/
private theorem chainEvents_head_event {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : HeadEvent} (listed : .head event ∈ events) :
    ∃ head previous, after.getHead config = .ok head ∧
      headEvent after optimistic genesisRoot previous head = .ok event := by
  obtain ⟨-, head, -, got, read, -⟩ := chainEvents_payloads made
  obtain ⟨previous, made⟩ := read event listed
  exact ⟨head, previous, got, made⟩

/-- A head event reads the head block, its state, and the two dependent roots of that state. -/
private theorem headEvent_spec {store : Store preset fork}
    {genesisRoot : Root} {previous : Slot} {head : ForkChoiceNode} {event : HeadEvent}
    (made : headEvent store optimistic genesisRoot previous head = .ok event) :
    ∃ state, store.blockState head.root = .ok state ∧ event.block = head.root ∧
      event.payloadStatus = apiPayloadStatus fork head.payloadStatus ∧
      dependentRoot state 1 (computeEpochAtSlot preset event.slot) genesisRoot =
        .ok event.currentEpochDependentRoot ∧
      dependentRoot state 0 (computeEpochAtSlot preset event.slot) genesisRoot =
        .ok event.nextEpochDependentRoot ∧
      event.executionOptimistic = isNodeExecutionOptimistic optimistic head := by
  unfold headEvent at made
  rcases h1 : store.block head.root with _ | block <;>
    rcases h2 : store.blockState head.root with _ | state <;>
    simp only [h1, h2, Except.mapError, bind, Except.bind, pure, Except.pure,
      reduceCtorEq] at made
  rcases h3 : dependentRoot state 1 (computeEpochAtSlot preset block.slot) genesisRoot
    with _ | current <;>
    rcases h4 : dependentRoot state 0 (computeEpochAtSlot preset block.slot) genesisRoot
      with _ | next <;>
    simp only [h3, h4, reduceCtorEq, Except.ok.injEq] at made
  subst made
  exact ⟨state, rfl, rfl, rfl, h3, h4, rfl⟩


/-- An answer of the attester duties carries the dependent root of its epoch. -/
private theorem dutiesResponse_attester {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    {envelope : ApiEnvelope}
    (made : dutiesResponse config state .attester epoch indices genesisRoot = .ok envelope) :
    ∃ root, dependentRoot state 1 epoch genesisRoot = .ok root ∧
      envelope.dependentRoot = some root := by
  simp only [dutiesResponse, bind, Except.bind, pure, Except.pure] at made
  rcases duties : attesterDuties state epoch indices with _ | list <;>
    rcases root : dependentRoot state 1 epoch genesisRoot with _ | found <;>
    simp only [duties, root, reduceCtorEq, Except.ok.injEq] at made
  exact ⟨found, rfl, by rw [← made]⟩

/-- A head event names the head of the store after the change, and the status of its payload. -/
theorem chainEvents_head {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : HeadEvent} (listed : .head event ∈ events) :
    ∃ head, after.getHead config = .ok head ∧ event.block = head.root ∧
      event.payloadStatus = apiPayloadStatus fork head.payloadStatus := by
  obtain ⟨head, previous, got, made⟩ := chainEvents_head_event made listed
  obtain ⟨-, -, block, status, -⟩ := headEvent_spec made
  exact ⟨head, got, block, status⟩

/-- A head event is optimistic exactly when the head node of the store after the change is. -/
theorem chainEvents_head_optimistic {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : HeadEvent} (listed : .head event ∈ events) :
    ∃ head, after.getHead config = .ok head ∧
      event.executionOptimistic = isNodeExecutionOptimistic optimistic head := by
  obtain ⟨head, previous, got, made⟩ := chainEvents_head_event made listed
  obtain ⟨-, -, -, -, -, -, flag⟩ := headEvent_spec made
  exact ⟨head, got, flag⟩

/-- A head event comes exactly when the head block changes, or its payload moves from empty to full.
-/
theorem chainEvents_head_iff {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent} {old new : ForkChoiceNode}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    (oldHead : before.getHead config = .ok old) (newHead : after.getHead config = .ok new) :
    (∃ event, .head event ∈ events) ↔ headChanged old new = true :=
  (chainEvents_triggers made oldHead newHead).1

/-- A reorganization comes exactly when the head changes and leaves the old head block behind.

The old head block is then not an ancestor of the new head. -/
theorem chainEvents_reorg_iff {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent} {old new : ForkChoiceNode}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    (oldHead : before.getHead config = .ok old) (newHead : after.getHead config = .ok new) :
    (∃ event, .chainReorg event ∈ events) ↔
      headChanged old new = true ∧ after.isAncestor new ⟨old.root, .pending⟩ = .ok false :=
  (chainEvents_triggers made oldHead newHead).2.1

/-- A reorganization names the new head block, and is optimistic exactly when the new head is. -/
theorem chainEvents_reorg_optimistic {config : Config} {genesisRoot : Root}
    {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : ChainReorgEvent} (listed : .chainReorg event ∈ events) :
    ∃ head, after.getHead config = .ok head ∧ event.newHeadBlock = head.root ∧
      event.executionOptimistic = isNodeExecutionOptimistic optimistic head := by
  obtain ⟨-, head, -, got, -, reorg, -⟩ := chainEvents_payloads made
  exact ⟨head, got, reorg event listed⟩

/-- With at least two slots in an epoch, the epoch after that of any slot fits in 64 bits. -/
theorem computeEpochAtSlot_succ_lt (slot : Slot) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    (computeEpochAtSlot preset slot).toNat + 1 < 2 ^ 64 := by
  unfold computeEpochAtSlot
  rw [UInt64.toNat_div]
  have := slot.toNat_lt
  have : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat / 2 :=
    Nat.div_le_div_left twoSlots (by omega)
  omega

/-- The dependent roots of a head event are those of the attester duties, from the head state.

The first is that of the duties of the epoch of the head, and the second that of the next epoch.

The second needs the next epoch to fit in 64 bits, as it does with at least two slots in an epoch.
-/
theorem chainEvents_dependent_roots_duties {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : HeadEvent} (listed : .head event ∈ events) :
    ∃ state, after.blockState event.block = .ok state ∧
      (∀ indices envelope, dutiesResponse config state .attester
          (computeEpochAtSlot preset event.slot) indices genesisRoot = .ok envelope →
        envelope.dependentRoot = some event.currentEpochDependentRoot) ∧
      ((computeEpochAtSlot preset event.slot).toNat + 1 < 2 ^ 64 →
        ∀ indices envelope, dutiesResponse config state .attester
          (computeEpochAtSlot preset event.slot + 1) indices genesisRoot = .ok envelope →
        envelope.dependentRoot = some event.nextEpochDependentRoot) := by
  obtain ⟨head, previous, -, made⟩ := chainEvents_head_event made listed
  obtain ⟨state, got, block, -, current, next, -⟩ := headEvent_spec made
  refine ⟨state, by rw [block]; exact got, ?_, ?_⟩
  · intro indices envelope answer
    obtain ⟨root, read, carried⟩ := dutiesResponse_attester answer
    rw [carried, Except.ok.inj (read.symm.trans current)]
  · intro room indices envelope answer
    obtain ⟨root, read, carried⟩ := dutiesResponse_attester answer
    rw [carried, Except.ok.inj (read.symm.trans (dependentRoot_succ_of_ok room next))]

/-- At the Gloas fork epoch, the root of the PTC duties is the next-epoch root of a head event.

The head must lie in that epoch, and the duties must come from the head state. -/
theorem chainEvents_ptc_root_at_fork {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : HeadEvent} (listed : .head event ∈ events)
    (atFork : computeEpochAtSlot preset event.slot = config.GLOAS_FORK_EPOCH) :
    ∃ state, after.blockState event.block = .ok state ∧
      ∀ indices envelope, dutiesResponse config state .ptc config.GLOAS_FORK_EPOCH indices
          genesisRoot = .ok envelope →
        envelope.dependentRoot = some event.nextEpochDependentRoot := by
  obtain ⟨head, previous, -, made⟩ := chainEvents_head_event made listed
  obtain ⟨state, got, block, -, -, next, -⟩ := headEvent_spec made
  refine ⟨state, by rw [block]; exact got, fun indices envelope answer => ?_⟩
  obtain ⟨root, read, carried⟩ := dutiesResponse_ptc_root answer
  rw [ite_eq_left rfl, ← atFork] at read
  rw [carried, Except.ok.inj (read.symm.trans next)]

/-- A finalized event comes exactly when the finalized checkpoint changes. -/
theorem chainEvents_finalized_iff {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events) :
    (∃ event, .finalizedCheckpoint event ∈ events) ↔
      before.finalizedCheckpoint ≠ after.finalizedCheckpoint := by
  obtain ⟨old, new, oldHead, newHead, -⟩ := chainEvents_payloads made
  exact (chainEvents_triggers made oldHead newHead).2.2

/-- A finalized event names the finalized checkpoint of the store after the change. -/
theorem chainEvents_finalized {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : FinalizedCheckpointEvent} (listed : .finalizedCheckpoint event ∈ events) :
    event.block = after.finalizedCheckpoint.root ∧
      event.epoch = after.finalizedCheckpoint.epoch := by
  obtain ⟨-, -, -, -, -, -, final⟩ := chainEvents_payloads made
  obtain ⟨block, epoch, -⟩ := final event listed
  exact ⟨block, epoch⟩

/-- A finalized event is optimistic exactly when the pending node of the checkpoint block is. -/
theorem chainEvents_finalized_optimistic {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : FinalizedCheckpointEvent} (listed : .finalizedCheckpoint event ∈ events) :
    event.executionOptimistic =
      isExecutionOptimistic optimistic after.finalizedCheckpoint.root := by
  obtain ⟨-, -, -, -, -, -, final⟩ := chainEvents_payloads made
  exact (final event listed).2.2

/-- A finalized event has an epoch above the finalized epoch before the change.

That holds when the finalized checkpoint advances from one store to the other.

Each handler of the fork choice makes it advance.
-/
theorem chainEvents_finalized_epoch {config : Config}
    {genesisRoot : Root} {before after : Store preset fork} {events : List ChainEvent}
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    (advance : CheckpointAdvances before.finalizedCheckpoint after.finalizedCheckpoint)
    {event : FinalizedCheckpointEvent} (listed : .finalizedCheckpoint event ∈ events) :
    before.finalizedCheckpoint.epoch < event.epoch := by
  rw [(chainEvents_finalized made listed).2]
  exact advance.epoch_lt ((chainEvents_finalized_iff made).mp ⟨event, listed⟩)

/-- After one move of a store of the fork choice, a finalized event has a greater epoch. -/
theorem chainEvents_finalized_epoch_of_handles {config : Config}
    {genesisRoot : Root} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {time : ℕ} {view : Set (Models.Network.Message preset fork)}
    {before after : Store preset fork} {events : List ChainEvent}
    (step : Models.Network.Handles config checks sources time view before after)
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    {event : FinalizedCheckpointEvent} (listed : .finalizedCheckpoint event ∈ events) :
    before.finalizedCheckpoint.epoch < event.epoch :=
  chainEvents_finalized_epoch made step.checkpointsAdvance.2 listed

/-- The event of a run of the fast confirmation rule names the confirmed block and its slot. -/
theorem fastConfirmationEvent_block {store : Store preset fork} {fcr : FastConfirmationStore}
    {currentSlot : Slot} {event : FastConfirmationEvent}
    (made : fastConfirmationEvent store fcr currentSlot = .ok event) :
    ∃ block, store.block fcr.confirmedRoot = .ok block ∧
      event = ⟨fcr.confirmedRoot, block.slot, currentSlot⟩ := by
  unfold fastConfirmationEvent at made
  cases h : store.block fcr.confirmedRoot <;>
    simp [h, bind, Except.bind, pure, Except.pure] at made
  exact ⟨_, rfl, made.symm⟩

end EthLib.Consensus.BeaconApi
