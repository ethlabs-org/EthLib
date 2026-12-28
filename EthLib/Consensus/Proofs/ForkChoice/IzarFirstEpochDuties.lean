module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Base.Proofs.Except
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.HistoryRun
import EthLib.Consensus.Proofs.Transition.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock

/-!
# The last Heze block fixes the duties of the first two Izar epochs

Write `F` for `IZAR_FORK_EPOCH`, which is at least 2 in this text.

The dependent root of an epoch tells a client whether duties found on one branch hold on another.

The rule in use has no exception for `F`: it names the last block at or before the end of `F - 2`.

That block does not fix the duties of `F`, since the upgrade reads the last Heze block.

Option 3 of issue 6106 of the Ethereum consensus specifications would change that.

It names the last block at or before the end of `F - 1`.

The issue is open, and neither the specification nor this library follows that option.

The theorems here say what such a root would fix.
-/

@[expose] public section

namespace EthLib.Consensus.IzarFirstEpoch

open Base Uint64 Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset .hegota} {anchorBlock : BeaconBlock preset .hegota}
  {store : Store preset .hegota} {start : Slot}

/-- A branch across the upgrade, from its last Heze block to a state of `F` or of `F + 1`.

The slot `start` is the first slot of `F`.

The last Heze block can be from before `F - 1`, when the slots after it are empty. -/
structure Branch (config : Config) (checks : SignatureChecks)
    (anchorBlock : BeaconBlock preset .hegota) (store : Store preset .hegota) (start : Slot)
    (after : BeaconState preset .pq) where
  /-- The root of the last Heze block. -/
  root : Root
  /-- The last Heze block. -/
  block : BeaconBlock preset .hegota
  /-- The state after the last Heze block. -/
  head : BeaconState preset .hegota
  /-- The state at `start`, after the upgrade. -/
  post : BeaconState preset .pq
  /-- The store knows this block at its root. -/
  known : store.blocks[root]? = some block
  /-- The store holds the state after it. -/
  held : store.blockStates[root]? = some head
  /-- The block is not the store's anchor.

  The store does not check that the header of the anchor state is that of the anchor block.

  So a node that started from the last Heze block is not covered. -/
  notAnchor : block ≠ anchorBlock
  /-- A zero state root is the mark of a header that is not filled yet.

  So this assumes that the state does not hash to zero. -/
  nonzero : block.stateRoot ≠ Vector.replicate 32 0
  /-- No other Heze block comes: empty slots lead to `start`, where the upgrade runs. -/
  projected : processSlotsAcross config checks ⟨.hegota, head⟩ start = .ok ⟨.pq, post⟩
  /-- Slots and Izar blocks lead to the state `after`. -/
  izar : Run config checks ⟨.pq, post⟩ ⟨.pq, after⟩
  /-- The state `after` is in `F` or in `F + 1`. -/
  near : (getCurrentEpoch after).toNat ≤ config.IZAR_FORK_EPOCH.toNat + 1

/-- Empty slots after a block record the root of that block at each slot, across the upgrade. -/
private theorem recorded_of_slots {count : Nat} {x y : ForkedBeaconState preset}
    {stateRoot root : Root}
    -- At least one slot takes `x` to `y`.
    (ok : advanceSlotsAcross config checks (count + 1) x = .ok y)
    -- The header of `x` waits for its state root, as after a block.
    (empty : x.state.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The state `x` has the root `stateRoot`.
    (hashed : hashTreeRoot x.state = .ok stateRoot)
    -- That root is not zero.
    (nonzero : stateRoot ≠ Vector.replicate 32 0)
    -- The header with that state root has the root `root`.
    (rooted : hashTreeRoot { x.state.latestBlockHeader with stateRoot := stateRoot } = .ok root) :
    -- The state `y` holds `root` at the slot before its own.
    readCircular y.state.blockRoots.elements (y.state.slot - 1) = .ok root := by
  obtain ⟨next, step, rest⟩ := bind_ok_iff.mp ok
  -- The first slot fills the header, and each slot records the root of the header.
  refine (invariant_of_advanceSlotsAcross (fun s =>
    s.state.latestBlockHeader = { x.state.latestBlockHeader with stateRoot := stateRoot } ∧
      readCircular s.state.blockRoots.elements (s.state.slot - 1) = .ok root)
    (fun {s t} held stepped => ?_) ?_ rest).2
  · obtain ⟨-, ⟨written, writtenHash, read⟩, -, _, -, header⟩ := advanceSlotAcross_cases stepped
    have same : t.state.latestBlockHeader =
        { x.state.latestBlockHeader with stateRoot := stateRoot } := by
      rw [header, held.1]
      exact ite_eq_right nonzero
    rw [same, rooted, Except.ok.injEq] at writtenHash
    exact ⟨same, writtenHash ▸ read⟩
  · obtain ⟨-, ⟨written, writtenHash, read⟩, -, filled, filledHash, header⟩ :=
      advanceSlotAcross_cases step
    rw [hashed, Except.ok.injEq] at filledHash
    subst filledHash
    rw [ite_eq_left empty] at header
    rw [header, rooted, Except.ok.injEq] at writtenHash
    exact ⟨header, writtenHash ▸ read⟩

/-- The state after the upgrade is at the first slot of `F`. -/
private theorem Branch.post_slot {after : BeaconState preset .pq}
    (branch : Branch config checks anchorBlock store start after) : branch.post.slot = start := by
  obtain ⟨later, across⟩ := processSlotsAcross_ok_iff.mp branch.projected
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  apply UInt64.toNat_inj.mp
  have moved := advanceSlotsAcross_slot _ across
  dsimp only at laterNat moved
  omega

/-- A state of a branch that reads a root at the last slot of `F - 1` reads the last Heze block. -/
private theorem Branch.root_eq (reachable : Store.Reachable config anchorState anchorBlock store)
    {after : BeaconState preset .pq}
    (branch : Branch config checks anchorBlock store start after)
    {last : Slot} (before : last.toNat + 1 = start.toNat) {root : Root}
    (read : getBlockRootAtSlot after last = .ok root) : branch.root = root := by
  obtain ⟨later, across⟩ := processSlotsAcross_ok_iff.mp branch.projected
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  dsimp only at laterNat across
  obtain ⟨-, hashed, bodyRoot, bodyRooted, header⟩ :=
    reachable.blockState_header branch.known branch.held branch.notAnchor
  obtain ⟨count, countEq⟩ : ∃ count, start.toNat - branch.head.slot.toNat = count + 1 :=
    ⟨start.toNat - branch.head.slot.toNat - 1, by omega⟩
  rw [countEq] at across
  have recorded := recorded_of_slots (root := branch.root) across (by rw [header]) hashed
    branch.nonzero (by
      dsimp only
      rw [header]
      exact (BeaconBlock.hashTreeRoot_header bodyRooted).trans (reachable.root branch.known))
  have lastEq : branch.post.slot - 1 = last := by
    rw [branch.post_slot]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_one]; omega)),
      UInt64.toNat_one]
    omega
  dsimp only at recorded
  rw [lastEq] at recorded
  obtain ⟨-, -, window, held⟩ := getBlockRootAtSlot_ok_iff.mp read
  have kept := branch.izar.blockRoots_of_lt (slot := last)
    (UInt64.lt_iff_toNat_lt.mpr (by dsimp only; rw [branch.post_slot]; omega)) window
  exact Except.ok.inj (recorded.symm.trans (kept.symm.trans held))

/-- Izar slots and blocks keep the proposer of each slot that both lookaheads cover. -/
private theorem lookahead_shifted {first after : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, first⟩ ⟨.pq, after⟩) :
    ProposerLookaheadShifted (⟨.pq, first⟩ : ForkedBeaconState preset) ⟨.pq, after⟩ := by
  have steps := run.chainSteps
  clear run
  generalize last : (⟨.pq, after⟩ : ForkedBeaconState preset) = y at steps
  induction steps generalizing after with
  | refl =>
    simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at last
    subst last
    exact .refl _
  | tail rest step ih =>
    subst last
    obtain ⟨m, rfl⟩ := fork_eq_of_chainSteps rest step
    refine (ih rfl).trans ?_ (Nat.le_refl _)
    rcases ChainStep.slot_or_block step with slot | ⟨_, _, block⟩
    · -- One slot is a count of slots of length one.
      exact proposerLookaheadShifted_advanceSlots (config := config) (checks := checks) 1
        (by simp only [advanceSlots, slot, bind, Except.bind, pure, Except.pure])
    · -- A block keeps the epoch and the lookahead.
      have sameEpoch := (frame_processBlock block).epochs.1
      have look := processBlock_proposerLookahead block
      unfold ProposerLookaheadShifted currentEpochStart
      refine ⟨Nat.le_of_eq (by dsimp only; rw [sameEpoch]), fun _ _ _ _ _ => ?_⟩
      dsimp only
      rw [sameEpoch, look]

/-- **The block root at the last slot of `F - 1` fixes the duties of `F` and of `F + 1`.**

Two branches with that root in common read the same attesters, proposers and payload committees.

Both start from one reachable Heze store, and their last Heze blocks are not its anchor.

This is not what the rule in use gives.

For `F` from 2 on, `compute_shuffling_dependent_slot` names the last slot of `F - 2`.

Two branches can agree there and still have different duties in `F`.

For example, a block of `F - 1` on one of them can slash a validator.

So the theorem names the last slot of `F - 1` itself, and does not take it from that function.

That the two branches share the root there is a premise.

Option 3 of issue 6106 of the Ethereum consensus specifications would name it for `F`.

The theorem holds whichever rule is in use, because it reads the root from the states.

That root names the last Heze block, and one store holds one state for it.

The upgrade, and all that these duties need after it, is computed from that state. -/
theorem duties_agree_of_last_heze_root
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The seed of an epoch reads the mix two epochs back, as in every preset.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The attesting sets are fixed at least one epoch ahead, as in every preset.
    (ahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The history of mixes is longer than three epochs, as in every preset.
    (history : 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The slots of three epochs fit in 64 bits.
    (windowFits : 3 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch `F + 2` fits in 64 bits.
    (epochFits : config.IZAR_FORK_EPOCH.toNat + 2 < 2 ^ 64)
    -- Gloas is active in `F`, so `F` has payload timeliness committees.
    (gloas : config.GLOAS_FORK_EPOCH ≤ config.IZAR_FORK_EPOCH)
    -- A store of Heze blocks, which the handlers build from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The slot `start` is the first slot of `F`.
    (startOk : computeStartSlotAtEpoch preset config.IZAR_FORK_EPOCH = .ok start)
    -- The slot `last` is the last slot of `F - 1`.
    {last : Slot} (before : last.toNat + 1 = start.toNat)
    -- One branch, with its last Heze block in that store, leads to the state `one`.
    {one two : BeaconState preset .pq} (left : Branch config checks anchorBlock store start one)
    -- Another such branch leads to the state `two`.
    (right : Branch config checks anchorBlock store start two)
    -- Assumed: the first branch has the block root `root` at the last slot of `F - 1`.
    {root : Root} (oneRoot : getBlockRootAtSlot one last = .ok root)
    -- Assumed: the second branch has the same block root there.
    (twoRoot : getBlockRootAtSlot two last = .ok root)
    -- The epoch is `F` or later.
    {epoch : Epoch} (first : config.IZAR_FORK_EPOCH ≤ epoch)
    -- It is at most `F + 1`.
    (final : epoch.toNat ≤ config.IZAR_FORK_EPOCH.toNat + 1) :
    -- Attesters: each committee read gives the same result, or the same error.
    --
    -- This does not say that a read succeeds.
    CommitteesKept epoch one two ∧
      getCommitteeCountPerSlot two epoch = getCommitteeCountPerSlot one epoch ∧
      -- Proposers: both states name one proposer for each slot that both lookaheads cover.
      --
      -- A lookahead starts with the epoch of its state.
      (∀ slot : Slot, computeEpochAtSlot preset slot = epoch →
        currentEpochStart one ≤ slot.toNat → currentEpochStart two ≤ slot.toNat →
        ∃ proposer,
          (one.proposerLookahead (by decide))[slot.toNat - currentEpochStart one]? =
            some proposer ∧
          (two.proposerLookahead (by decide))[slot.toNat - currentEpochStart two]? =
            some proposer) ∧
      -- Payload timeliness committees: both states give each slot one committee.
      ∀ slot, computeEpochAtSlot preset slot = epoch → ∃ members,
        getPtc config one (by decide) slot = .ok members ∧
          getPtc config two (by decide) slot = .ok members := by
  have fulu : Base.Fork.fusaka ≤ Base.Fork.pq := by decide
  have glamsterdam : Base.Fork.glamsterdam ≤ Base.Fork.pq := by decide
  have izar : Base.Fork.izar ≤ Base.Fork.pq := by decide
  -- One root is one Heze state, and so one upgraded state.
  have postSame : left.post = right.post := by
    have sameRoot := (left.root_eq reachable before oneRoot).trans
      (right.root_eq reachable before twoRoot).symm
    have sameHead : left.head = right.head :=
      Option.some.inj (left.held.symm.trans (sameRoot ▸ right.held))
    have same := left.projected.symm.trans (sameHead ▸ right.projected)
    simpa using same
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := preset.slotsPerEpoch_toNat_pos
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have firstNat := UInt64.le_iff_toNat_le.mp first
  have one_nat : preset.MIN_SEED_LOOKAHEAD.toNat = 1 := by rw [lookahead]; rfl
  have postEpoch : (getCurrentEpoch left.post).toNat = config.IZAR_FORK_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat, left.post_slot, startNat, Nat.mul_div_cancel _ positive]
  have toOne := left.izar
  have toTwo : Run config checks ⟨.pq, left.post⟩ ⟨.pq, two⟩ := postSame ▸ right.izar
  have oneLow := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toOne.chainSteps)
  have twoLow := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toTwo.chainSteps)
  have oneNear := left.near
  have twoNear := right.near
  dsimp only at oneLow twoLow
  obtain ⟨kept, count⟩ := (runKept_of_chainSteps toOne.chainSteps).committees_agree
    (runKept_of_chainSteps toTwo.chainSteps) (epoch := epoch) (by omega)
    (by
      have := epoch.toNat_lt
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      omega)
    (by omega) (by omega)
    (fun _ => ⟨RingApart.of_window lookahead three (by omega) (by omega),
      RingApart.of_window lookahead three (by omega) (by omega)⟩)
  refine ⟨kept, count, fun slot here oneEarly twoEarly => ?_, fun slot here => ?_⟩
  · -- The upgraded state names a proposer for each slot of `F` and `F + 1`.
    have slotEpoch := congrArg UInt64.toNat here
    rw [computeEpochAtSlot, UInt64.toNat_div] at slotEpoch
    have whole := Nat.div_add_mod slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have rest := Nat.mod_lt slot.toNat positive
    rw [slotEpoch] at whole
    have low := Nat.mul_le_mul_left preset.SLOTS_PER_EPOCH.toNat firstNat
    have high := Nat.mul_le_mul_left preset.SLOTS_PER_EPOCH.toNat final
    rw [Nat.mul_add, Nat.mul_one] at high
    have base : currentEpochStart left.post =
        preset.SLOTS_PER_EPOCH.toNat * config.IZAR_FORK_EPOCH.toNat := by
      rw [currentEpochStart, postEpoch, Nat.mul_comm]
    have inside : slot.toNat - currentEpochStart left.post <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [one_nat, base]
      omega
    have found := Vector.getElem?_eq_getElem (xs := left.post.proposerLookahead (by decide)) inside
    exact ⟨_, ((lookahead_shifted toOne).2 fulu fulu slot.toNat oneEarly
        (by dsimp only; omega)).trans found,
      ((lookahead_shifted toTwo).2 fulu fulu slot.toNat twoEarly
        (by dsimp only; omega)).trans found⟩
  · have read : ∀ {state : BeaconState preset .pq},
        Run config checks ⟨.pq, left.post⟩ ⟨.pq, state⟩ →
        (getCurrentEpoch left.post).toNat ≤ (getCurrentEpoch state).toNat →
        (getCurrentEpoch state).toNat ≤ config.IZAR_FORK_EPOCH.toNat + 1 → ∃ members,
          getPtc config state (by decide) slot = .ok members ∧
            Vector.toList <$> getPtc config left.post (by decide) slot = .ok members.toList := by
      intro state run low high
      have window : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat <
          2 ^ 64 := by rw [one_nat]; exact windowFits
      obtain ⟨members, found⟩ := getPtc_exists (config := config) (state := state) (by decide)
        (slot := slot) positive (by omega) window
        (by rw [here]; exact UInt64.le_trans gloas first) (by rw [here]; omega)
        (by rw [here]; omega)
      exact ⟨members, found, getPtc_ok_of_chainSteps run.chainSteps (.inr izar) glamsterdam
        (by rw [here]; dsimp only; omega) (by dsimp only; omega) window found⟩
    obtain ⟨members, oneRead, oneShared⟩ := read toOne oneLow oneNear
    obtain ⟨others, twoRead, twoShared⟩ := read toTwo twoLow twoNear
    have same : members = others :=
      Vector.toList_inj.mp (Except.ok.inj (oneShared.symm.trans twoShared))
    exact ⟨members, oneRead, same ▸ twoRead⟩

/-- **The dependent root in use fixes the duties of `F + 1`, the epoch after the upgrade.**

For `F + 1`, `compute_shuffling_dependent_slot` already names the last slot of `F - 1`.

So this needs no change of the rule, unlike the same statement for `F`. -/
theorem duties_agree_of_dependentRoot_next
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The seed of an epoch reads the mix two epochs back, as in every preset.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The attesting sets are fixed at least one epoch ahead, as in every preset.
    (ahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The history of mixes is longer than three epochs, as in every preset.
    (history : 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The slots of three epochs fit in 64 bits.
    (windowFits : 3 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch `F + 2` fits in 64 bits.
    (epochFits : config.IZAR_FORK_EPOCH.toNat + 2 < 2 ^ 64)
    -- Gloas is active in `F`, so `F` has payload timeliness committees.
    (gloas : config.GLOAS_FORK_EPOCH ≤ config.IZAR_FORK_EPOCH)
    -- A store of Heze blocks, which the handlers build from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The slot `start` is the first slot of `F`.
    (startOk : computeStartSlotAtEpoch preset config.IZAR_FORK_EPOCH = .ok start)
    -- One branch, with its last Heze block in that store, leads to the state `one`.
    {one two : BeaconState preset .pq} (left : Branch config checks anchorBlock store start one)
    -- Another such branch leads to the state `two`.
    (right : Branch config checks anchorBlock store start two)
    -- The epoch is `F + 1`.
    {epoch : Epoch} (next : epoch.toNat = config.IZAR_FORK_EPOCH.toNat + 1)
    -- The slot `last` is its dependent slot under the rule in use.
    {last : Slot} (lastOk : computeShufflingDependentSlot preset epoch = .ok last)
    -- The first branch has the block root `root` there.
    {root : Root} (oneRoot : getBlockRootAtSlot one last = .ok root)
    -- The second branch has the same block root there.
    (twoRoot : getBlockRootAtSlot two last = .ok root) :
    -- Attesters: each committee read gives the same result, or the same error.
    --
    -- This does not say that a read succeeds.
    CommitteesKept epoch one two ∧
      getCommitteeCountPerSlot two epoch = getCommitteeCountPerSlot one epoch ∧
      -- Proposers: both states name one proposer for each slot that both lookaheads cover.
      --
      -- A lookahead starts with the epoch of its state.
      (∀ slot : Slot, computeEpochAtSlot preset slot = epoch →
        currentEpochStart one ≤ slot.toNat → currentEpochStart two ≤ slot.toNat →
        ∃ proposer,
          (one.proposerLookahead (by decide))[slot.toNat - currentEpochStart one]? =
            some proposer ∧
          (two.proposerLookahead (by decide))[slot.toNat - currentEpochStart two]? =
            some proposer) ∧
      -- Payload timeliness committees: both states give each slot one committee.
      ∀ slot, computeEpochAtSlot preset slot = epoch → ∃ members,
        getPtc config one (by decide) slot = .ok members ∧
          getPtc config two (by decide) slot = .ok members := by
  -- The dependent slot of `F + 1` is the slot before the first slot of `F`.
  have before : last.toNat + 1 = start.toNat := by
    obtain ⟨begin, beginOk, rfl⟩ := map_ok_iff.mp lastOk
    have beginNat := (computeStartSlotAtEpoch_ok_iff.mp beginOk).2
    rw [toNat_saturatingSub, lookahead, next, UInt64.toNat_one, Nat.add_sub_cancel] at beginNat
    have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have later := UInt64.lt_iff_toNat_lt.mp (processSlotsAcross_ok_iff.mp left.projected).1
    rw [toNat_saturatingSub, UInt64.toNat_one]
    omega
  exact duties_agree_of_last_heze_root three lookahead ahead history windowFits epochFits gloas
    reachable startOk before left right oneRoot twoRoot
    (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega)

end EthLib.Consensus.IzarFirstEpoch
