module

public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.TargetVotes
public import EthLib.Consensus.Proofs.Transition.TargetUpgrades
public import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: the states of a chain between two states of a run

A run from `x` reaches each state of a chain from `x` to its end, if no two of them share a root.

A slot step records the root of the state before it, and a block keeps that record.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A slot step moves the slot on by one and records the root of the state before it.

The root sits in the buffer of state roots, at the slot of the state before the step. -/
theorem advanceSlotAcross_stateRoots {forked after : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok after) :
    after.state.slot.toNat = forked.state.slot.toNat + 1 ∧
      ∃ root, SszType.hashTreeRoot forked.state = .ok root ∧
        readCircular after.state.stateRoots.elements forked.state.slot = .ok root := by
  simp only [advanceSlotAcross, bind_ok_iff] at computed
  obtain ⟨advanced, advancedOk, upgraded⟩ := computed
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  obtain ⟨root, hashed, written⟩ := processSlot_stateRoots run.cachedOk
  -- The epoch step keeps the buffer of state roots.
  have kept : run.epoched.stateRoots = run.cached.stateRoots := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨_, justifiedOk, frame⟩ := processEpoch_frame epochedOk
      exact frame.stateRoots.trans (processJustificationAndFinalization_stateRoots justifiedOk)
    · rw [same]
  refine ⟨(congrArg UInt64.toNat (processUpgrades_slot upgraded)).trans run.next_toNat,
    root, hashed, ?_⟩
  rw [processUpgrades_stateRoots upgraded]
  change readCircular run.epoched.stateRoots.elements _ = _
  rw [kept]
  exact readCircular_writeCircular written

/-- A step of a chain is a slot step, or a block step that keeps the slot and the state roots.

A block step needs a latest block header from an earlier slot, and leaves one at its slot. -/
theorem ChainStep.slot_or_header {u w : ForkedBeaconState preset}
    (step : ChainStep config checks u w) :
    advanceSlotAcross config checks u = .ok w ∨
      w.state.slot = u.state.slot ∧ w.state.stateRoots = u.state.stateRoots ∧
        u.state.latestBlockHeader.slot < u.state.slot ∧
        w.state.latestBlockHeader.slot = w.state.slot := by
  cases step with
  | slot ok => exact .inl ok
  | block engine signed validateResult ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot processed
    obtain ⟨_, _, kept⟩ := latestBlockHeader_processBlock processed
    have slot := (frame_processBlock processed).slot
    exact .inr ⟨slot, processBlock_stateRoots processed, atSlot ▸ newer,
      by rw [kept, slot]; exact atSlot⟩

/-- The slot never falls along a chain. -/
theorem slot_le_of_chainSteps {u w : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) u w) :
    u.state.slot.toNat ≤ w.state.slot.toNat := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step before =>
    rcases step.slot_or_header with ok | ⟨slot, -⟩
    · have := (advanceSlotAcross_stateRoots ok).1
      omega
    · rw [slot]
      exact before

/-- A slot takes at most one block: a step after a block at the same slot is a slot step. -/
theorem ChainStep.slot_of_block {u v w : ForkedBeaconState preset}
    (first : ChainStep config checks u v) (second : ChainStep config checks v w)
    (same : v.state.slot = u.state.slot) : advanceSlotAcross config checks v = .ok w := by
  rcases first.slot_or_header with ok | ⟨-, -, -, spent⟩
  · have := (advanceSlotAcross_stateRoots ok).1
    rw [same] at this
    omega
  rcases second.slot_or_header with ok | ⟨-, -, fresh, -⟩
  · exact ok
  · rw [spent] at fresh
    exact absurd fresh (UInt64.lt_irrefl _)

/-- Each step of a chain raises the slot, or keeps it and spends the block of that slot.

So twice the slot, plus one once the slot has its block, rises at each step. -/
private theorem ChainStep.rank_lt {u w : ForkedBeaconState preset}
    (step : ChainStep config checks u w) :
    2 * u.state.slot.toNat + (if u.state.latestBlockHeader.slot < u.state.slot then 0 else 1) <
      2 * w.state.slot.toNat +
        (if w.state.latestBlockHeader.slot < w.state.slot then 0 else 1) := by
  rcases step.slot_or_header with ok | ⟨slot, -, fresh, spent⟩
  · have := (advanceSlotAcross_stateRoots ok).1
    split <;> split <;> omega
  · rw [spent, slot]
    simp only [fresh, ↓reduceIte, UInt64.lt_irrefl]
    omega

/-- Two states that each reach the other along a chain are the same state.

So a chain has no cycle. -/
theorem eq_of_chainSteps_of_chainSteps {u w : ForkedBeaconState preset}
    (forward : Relation.ReflTransGen (ChainStep config checks) u w)
    (back : Relation.ReflTransGen (ChainStep config checks) w u) : u = w := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp forward with same | steps
  · exact same.symm
  have rises : ∀ {a b : ForkedBeaconState preset},
      Relation.TransGen (ChainStep config checks) a b →
      2 * a.state.slot.toNat +
          (if a.state.latestBlockHeader.slot < a.state.slot then 0 else 1) <
        2 * b.state.slot.toNat +
          (if b.state.latestBlockHeader.slot < b.state.slot then 0 else 1) := by
    intro a b chain
    induction chain with
    | single step => exact step.rank_lt
    | tail _ step before => exact Nat.lt_trans before step.rank_lt
  exact absurd (rises (steps.trans_left back)) (Nat.lt_irrefl _)

/-- A run to a state later than its first reaches it by a last slot step and then blocks.

The blocks keep the slot and the state roots that the slot step left.

The run to each end of that slot step is a prefix of the run. -/
theorem Run.exists_last_slot {x z : ForkedBeaconState preset} (pre : Run config checks x z)
    (later : x.state.slot.toNat < z.state.slot.toNat) :
    ∃ (y y' : ForkedBeaconState preset) (first : Run config checks x y)
      (second : Run config checks x y'),
      (∃ rest, first.append rest = pre) ∧ (∃ rest, second.append rest = pre) ∧
      advanceSlotAcross config checks y = .ok y' ∧
      Relation.ReflTransGen (ChainStep config checks) y' z ∧
      y'.state.slot = z.state.slot ∧ y'.state.stateRoots = z.state.stateRoots := by
  induction pre with
  | nil => exact absurd later (Nat.lt_irrefl _)
  | @snoc middle last pre step ih =>
    rcases step.chainStep.slot_or_header with ok | ⟨slot, roots, -⟩
    · exact ⟨middle, last, pre, pre.snoc step, ⟨.snoc .nil step, rfl⟩, ⟨.nil, rfl⟩, ok, .refl,
        rfl, rfl⟩
    · obtain ⟨y, y', first, second, ⟨rest, firstEq⟩, ⟨rest', secondEq⟩, ok, toMiddle, slotEq,
        rootsEq⟩ := ih (by rw [← slot]; exact later)
      exact ⟨y, y', first, second, ⟨rest.snoc step, by rw [← firstEq]; rfl⟩,
        ⟨rest'.snoc step, by rw [← secondEq]; rfl⟩, ok, toMiddle.tail step.chainStep,
        slotEq.trans slot.symm, rootsEq.trans roots.symm⟩

/-- A run reaches each state of a chain between its ends, given that two roots at a slot agree.

It assumes that a state of the chain and a state of the run at one slot with one root are equal.

The run to that state is a prefix of the run. -/
private theorem Run.exists_prefix_of_chainSteps_of_read {x last : ForkedBeaconState preset}
    (run : Run config checks x last)
    -- Assume a state of the chain and a state of the run at one slot with one root are equal.
    (agree : ∀ (u v : ForkedBeaconState preset) (root : Root),
      Relation.ReflTransGen (ChainStep config checks) x u →
      Relation.ReflTransGen (ChainStep config checks) u last →
      (∃ (pre : Run config checks x v) (rest : Run config checks v last), pre.append rest = run) →
      u.state.slot = v.state.slot →
      SszType.hashTreeRoot u.state = .ok root → SszType.hashTreeRoot v.state = .ok root → u = v)
    {forked : ForkedBeaconState preset}
    (reach : Relation.ReflTransGen (ChainStep config checks) x forked)
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last) :
    ∃ (pre : Run config checks x forked) (rest : Run config checks forked last),
      pre.append rest = run := by
  revert reach
  induction toLast using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => ⟨run, .nil, rfl⟩
  | @head u w step rest ih =>
    intro reach
    obtain ⟨pre, after, preEq⟩ := ih (reach.tail step)
    -- A prefix of the run to `w` is a prefix of the run.
    have toRun : ∀ {y : ForkedBeaconState preset} (first : Run config checks x y),
        (∃ more, first.append more = pre) →
        ∃ (pre' : Run config checks x y) (rest' : Run config checks y last),
          pre'.append rest' = run := by
      intro y first ⟨more, moreEq⟩
      exact ⟨first, more.append after, by rw [Run.append_assoc, moreEq, preEq]⟩
    have low := slot_le_of_chainSteps reach
    -- The last slot step of the run to `w`, from `y` to `y'`, read at the slot of `y`.
    have recorded : ∀ {y y' : ForkedBeaconState preset},
        advanceSlotAcross config checks y = .ok y' → y'.state.stateRoots = w.state.stateRoots →
        ∃ root, SszType.hashTreeRoot y.state = .ok root ∧
          readCircular w.state.stateRoots.elements y.state.slot = .ok root := by
      intro y y' ok roots
      obtain ⟨-, root, hashed, read⟩ := advanceSlotAcross_stateRoots ok
      exact ⟨root, hashed, roots ▸ read⟩
    rcases step.slot_or_header with ok | ⟨slot, roots, -⟩
    · -- A slot step from `u` records its root at the slot of `u`.
      obtain ⟨moved, root, hashed, read⟩ := advanceSlotAcross_stateRoots ok
      obtain ⟨y, y', first, -, firstPre, -, yOk, toW, slotEq, rootsEq⟩ :=
        pre.exists_last_slot (by omega)
      obtain ⟨root', hashed', read'⟩ := recorded yOk rootsEq
      have ySlot : y.state.slot = u.state.slot := by
        have := (advanceSlotAcross_stateRoots yOk).1
        rw [slotEq] at this
        exact UInt64.toNat_inj.mp (by omega)
      rw [ySlot, read] at read'
      cases read'
      cases agree u y root reach (.head (.slot ok) rest) (toRun first firstPre) ySlot.symm hashed
        hashed'
      exact toRun first firstPre
    · rcases Relation.ReflTransGen.cases_tail reach with same | ⟨z, toZ, last⟩
      · -- The block follows the first state.
        subst same
        exact ⟨.nil, pre.append after, by rw [Run.nil_append, preEq]⟩
      rcases last.slot_or_header with ok | ⟨zSlot, -, -, -⟩
      · -- The block follows a slot step from `z`, which records the root of `z`.
        obtain ⟨moved, root, hashed, read⟩ := advanceSlotAcross_stateRoots ok
        have zLow := slot_le_of_chainSteps toZ
        obtain ⟨y, y', first, second, firstPre, secondPre, yOk, toW, slotEq, rootsEq⟩ :=
          pre.exists_last_slot (by rw [slot]; omega)
        obtain ⟨root', hashed', read'⟩ := recorded yOk rootsEq
        have ySlot : y.state.slot = z.state.slot := by
          have := (advanceSlotAcross_stateRoots yOk).1
          rw [slotEq, slot] at this
          exact UInt64.toNat_inj.mp (by omega)
        rw [ySlot, roots, read] at read'
        cases read'
        cases agree z y root toZ (.head last (.head step rest)) (toRun first firstPre) ySlot.symm
          hashed hashed'
        -- The slot step is a function, so the state after it is the state of the run.
        cases ok.symm.trans yOk
        exact toRun second secondPre
      · -- A slot takes at most one block, so the step after the block of `z` is a slot step.
        have := (advanceSlotAcross_stateRoots (last.slot_of_block step zSlot)).1
        rw [slot] at this
        omega


/-- A run reaches each state of a chain between its ends, or two states share a root.

The chain may hold blocks that the run does not check, such as blocks with any execution engine.

A slot step records the root of the state before it, so the chain agrees with the run there.

A block follows a slot step or the first state, since a slot takes at most one block.

The run to that state is a prefix of the run.

Otherwise a state of the chain and a different state of the run share a slot and a root. -/
theorem Run.exists_prefix_or_sharedRoot_of_chainSteps {x last : ForkedBeaconState preset}
    (run : Run config checks x last) {forked : ForkedBeaconState preset}
    (reach : Relation.ReflTransGen (ChainStep config checks) x forked)
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last) :
    (∃ (pre : Run config checks x forked) (rest : Run config checks forked last),
      pre.append rest = run) ∨
    ∃ (u v : ForkedBeaconState preset) (root : Root), u ≠ v ∧
      Relation.ReflTransGen (ChainStep config checks) x u ∧
      Relation.ReflTransGen (ChainStep config checks) u last ∧
      (∃ (pre : Run config checks x v) (rest : Run config checks v last), pre.append rest = run) ∧
      u.state.slot = v.state.slot ∧
      SszType.hashTreeRoot u.state = .ok root ∧ SszType.hashTreeRoot v.state = .ok root := by
  by_cases shared : ∃ (u v : ForkedBeaconState preset) (root : Root), u ≠ v ∧
      Relation.ReflTransGen (ChainStep config checks) x u ∧
      Relation.ReflTransGen (ChainStep config checks) u last ∧
      (∃ (pre : Run config checks x v) (rest : Run config checks v last), pre.append rest = run) ∧
      u.state.slot = v.state.slot ∧
      SszType.hashTreeRoot u.state = .ok root ∧ SszType.hashTreeRoot v.state = .ok root
  · exact .inr shared
  · refine .inl (run.exists_prefix_of_chainSteps_of_read ?_ reach toLast)
    intro u v root fromX toEnd onRun slot one two
    exact Classical.byContradiction fun differ =>
      shared ⟨u, v, root, differ, fromX, toEnd, onRun, slot, one, two⟩

/-- No two states of the chains from `x` to `last` share a hash tree root.

For two sized states of one fork, a shared root is a collision of SHA-256 in their root trees.

No theorem covers two states of different forks. -/
def ChainRootsDistinct (config : Config) (checks : SignatureChecks)
    (x last : ForkedBeaconState preset) : Prop :=
  ∀ u v : ForkedBeaconState preset,
    Relation.ReflTransGen (ChainStep config checks) x u →
    Relation.ReflTransGen (ChainStep config checks) u last →
    Relation.ReflTransGen (ChainStep config checks) x v →
    Relation.ReflTransGen (ChainStep config checks) v last →
    ∀ root, SszType.hashTreeRoot u.state = .ok root →
      SszType.hashTreeRoot v.state = .ok root → u = v

/-- A run reaches each state of a chain between its ends.

It assumes that no two states of the chains from `x` to the last state share a root.

The run to that state is a prefix of the run. -/
theorem Run.exists_prefix_of_chainSteps {x last : ForkedBeaconState preset}
    (run : Run config checks x last)
    -- Assume no two states of the chains from `x` to `last` share a root.
    (distinct : ChainRootsDistinct config checks x last)
    {forked : ForkedBeaconState preset}
    (reach : Relation.ReflTransGen (ChainStep config checks) x forked)
    (toLast : Relation.ReflTransGen (ChainStep config checks) forked last) :
    ∃ (pre : Run config checks x forked) (rest : Run config checks forked last),
      pre.append rest = run := by
  rcases run.exists_prefix_or_sharedRoot_of_chainSteps reach toLast with found |
    ⟨u, v, root, differ, fromX, toEnd, ⟨pre, rest, -⟩, -, one, two⟩
  · exact found
  · exact absurd (distinct u v fromX toEnd pre.chainSteps rest.chainSteps root one two) differ

end EthLib.Consensus
