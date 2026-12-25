module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalAnchor
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootHeld
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.RootViability
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder

/-!
# Honest heads over time from a historical anchor

The historical-anchor step keeps one honest head on the confirmed block at one time.

It assumes that every honest head descends from the block at each earlier time since the call.

An induction on time removes that assumption, so the block stays on every honest head chain.

A checked call's confirmed root stays viable up to the time, or accountable-safety evidence holds.
-/

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Coverage up to a time follows from one step at each time, or the step's alternative holds. -/
private theorem cover_of_steps {root : Root} {first last : ℕ} {P : Prop}
    -- At each `T` from `first` to `last`, earlier coverage puts the heads at `T` on `root`, or `P`.
    (step : ∀ T, first ≤ T → T ≤ last → HonestHeadsCover (e := e) root first T →
      ∀ a ∈ J, ∀ i hd, (e.world i).time = T →
        UpToDate config checks sources (e.world i).time ((e.world i).view a)
          ((e.world i).state a) →
        ((e.world i).state a).getHead config = .ok hd →
        ((e.world i).state a).isAncestor hd { root } = .ok true ∨ P) :
    -- Each up-to-date honest head from `first` through `last` descends from `root`, or `P` holds.
    HonestHeadsCover (e := e) root first (last + 1) ∨ P := by
  by_cases alternative : P
  · exact .inr alternative
  left
  -- Coverage up to each bound `T ≤ last + 1`, by induction on `T`.
  have all : ∀ T, T ≤ last + 1 → HonestHeadsCover (e := e) root first T := by
    intro T
    induction T with
    | zero => intro _ earlier low high; omega
    | succ T ih =>
      intro bound earlier low high a ha i hd atTime upToDate headOk
      by_cases before : earlier < T
      · exact ih (by omega) earlier low before a ha i hd atTime upToDate headOk
      have same : earlier = T := by omega
      subst same
      exact (step earlier low (by omega) (ih (by omega)) a ha i hd atTime upToDate
        headOk).resolve_right alternative
  exact all (last + 1) le_rfl

/-- Every epoch is at most the largest 64-bit value. -/
private theorem epoch_le_max (epoch : Epoch) : epoch ≤ UInt64.ofNat (2 ^ 64 - 1) :=
  UInt64.le_iff_toNat_le.mpr (by
    have := epoch.toNat_lt_size
    have largest : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := rfl
    rw [largest]
    simp only [UInt64.size] at this
    omega)

/-- A root that a receiver keeps viable is held with the caller's block, or the stores collide. -/
private theorem known_or_collision_of_viable {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The caller `u` is honest.
    {u w : ValidatorIndex} (caller : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {n k : ℕ} {root : Root} {block : BeaconBlock preset fork}
    -- The nodes of the receiver's filtered tree.
    {nodes : List ForkChoiceNode}
    -- At event `n`, the caller's store holds `block` at `root`.
    (callerHeld : ((e.world n).state u).blocks[root]? = some block)
    -- At event `k`, the receiver's filtered tree, from its justified block, is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config = .ok nodes)
    -- The receiver's justified checkpoint descends from `root`.
    (route : ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or the pending node of `root` is in the filtered tree.
      ({ root } : ForkChoiceNode) ∈ nodes) :
    -- At event `k`, the receiver's store holds the same block at `root`.
    ((e.world k).state w).blocks[root]? = some block ∨
      -- Or the caller's and the receiver's stores hold different blocks at one root.
      ∃ r evidence, Store.findBlockCollision ((e.world n).state u) ((e.world k).state w) [r] =
        some evidence := by
  have reached := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored)
  -- In both cases some receiver node descends from the root.
  have descends : ∃ node, ((e.world k).state w).isAncestor node ⟨root, .pending⟩ = .ok true := by
    rcases route with below | inTree
    · exact ⟨_, below⟩
    obtain ⟨-, ⟨held, found⟩, -⟩ := Store.filterNodeTree_mem tree _ inTree
    exact ⟨_, Store.isAncestor_self (node := ⟨root, .pending⟩) found⟩
  obtain ⟨node, descends⟩ := descends
  rcases parent_read_or_collision (reached n u caller) (reached k w receiver) callerHeld
      descends with held | ⟨left, right, searched, -⟩
  · exact .inl held
  · exact .inr ⟨root, _, searched⟩

/-- A receiver that keeps the root viable relates it to each earlier finalized checkpoint. -/
private theorem receiverFinality_of_viable {last : ℕ} {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Up to time `last`, no honest store holds the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- This same-store family places each earlier finalized checkpoint below the justified block.
    (family : ∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ last →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- Event `k` is at time `last` at the latest.
    {k : ℕ} (bounded : (e.world k).time ≤ last)
    {root : Root} {block : BeaconBlock preset fork}
    -- At event `k`, the receiver's store holds `block` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some block)
    -- Let `nodes` be a list of fork-choice nodes.
    {nodes : List ForkChoiceNode}
    -- At event `k`, the receiver's filtered tree, from its justified block, is `nodes`.
    (tree : ((e.world k).state w).getFilteredNodeTree config = .ok nodes)
    -- The receiver's justified checkpoint descends from `root`.
    (route : ((e.world k).state w).isAncestor
        { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or the pending node of `root` is in the filtered tree.
      ({ root } : ForkChoiceNode) ∈ nodes) :
    -- The receiver relates `root` to each earlier finalized checkpoint of its store.
    ReceiverFinalityCovers (e := e) w k root block := by
  have reached := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w
    receiver
  have lower := reached.parentsBelow (UInt64.le_of_eq anchorSlot) (absent w receiver k bounded)
  -- The root is below the justified block, or in the filtered tree.
  --
  -- When the root is in the filtered tree, the viable-leaf argument of the duty step applies.
  rcases rootFinal_or_justified_covers anchored start anchorSlot family receiver bounded
      lower known tree route with below | final
  swap
  · intro k' earlier _
    exact .inl (final k' earlier)
  intro k' earlier _
  -- The walk from the justified block to the root's slot reaches the root.
  obtain ⟨reached, walk, rooted⟩ := Store.getAncestor_of_isAncestor known below
  -- The walk from the justified block to the boundary reaches the finalized block.
  have read := family w receiver k' k earlier bounded
  obtain ⟨boundary, reachedNode, boundaryOk, boundaryWalk, reachedRoot⟩ :=
    Store.getCheckpointBlock_walk_root read
  -- When the root is below the justified block, the checkpoint is below the root or above it.
  --
  -- Below the root, the root's walk reaches it.
  --
  -- Above the root, it descends from the root.
  by_cases early : boundary ≤ block.slot
  · -- The boundary is at or below the root: the root reads the justified block's checkpoint.
    exact .inl ⟨boundary, boundaryOk, early,
      Store.getCheckpointBlock_of_descendant known below boundaryOk early read⟩
  · -- The boundary is above the root: the finalized block's walk passes the root.
    right
    have late : block.slot ≤ boundary := UInt64.le_of_lt (UInt64.not_le.mp early)
    have through := Store.getAncestor_trans late boundaryWalk
    rw [walk] at through
    obtain ⟨pendingReached, pendingWalk, pendingRoot⟩ :=
      Store.getAncestor_pending_root through.symm
    rw [reachedRoot] at pendingWalk
    exact Store.isAncestor_of_getAncestor_root known rfl pendingWalk (pendingRoot.trans rooted)

/-- An honest store's clock reads above a held block whose slot is positive. -/
private theorem receiver_clock_reads {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The receiver `w` is honest, read at event `k`.
    {w : ValidatorIndex} (receiver : w ∈ J) (k : ℕ)
    -- A root and its block.
    {root : Root} {block : BeaconBlock preset fork}
    -- At event `k`, the receiver's store holds `block` at `root`.
    (known : ((e.world k).state w).blocks[root]? = some block)
    -- The slot of the block is positive.
    (positive : 0 < block.slot.toNat) :
    -- The store reads its current slot `current`.
    ∃ current epoch last, ((e.world k).state w).getCurrentSlot config = .ok current ∧
      -- It reads its current epoch.
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch ∧
      -- The previous slot `last` is computed without underflow.
      subChecked current 1 = .ok last ∧
      -- The block is at or before the current slot.
      block.slot ≤ current := by
  have forward := e.forwardReachable
    (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored) k w receiver
  obtain ⟨current, currentOk, blocks, _⟩ :=
    forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have above := blocks root block known
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The store's current slot is at or above the block's slot, so its previous slot is checked.
  have lastOk : subChecked current 1 = .ok (current - 1) := by
    apply subChecked_ok_iff.mpr
    have := UInt64.le_iff_toNat_le.mp above
    refine ⟨UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one]; omega), ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
      (by simp only [UInt64.toNat_one]; omega))]
  exact ⟨current, _, _, currentOk, epochOk, lastOk, above⟩

/-- An honest duty for a target after the call's epoch lies between the call and a store. -/
private theorem signer_duty_window {anchor : Store preset fork} {Δ : ℕ}
    -- The call's slot, start and epoch, the store's slot, the receiver, the signer and its vote.
    {callSlot current : Slot} {callStart : UInt64} {callEpoch : Epoch} {w v : ValidatorIndex}
    {k i : ℕ} {m : Message preset fork} {data : AttestationData}
    -- Each honest store starts from the anchor.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- The call's slot starts at `callStart`.
    (callStartOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callStart)
    -- The call's slot is in the epoch `callEpoch`.
    (callEpochEq : computeEpochAtSlot preset callSlot = callEpoch)
    -- The receiver `w` is honest.
    (receiver : w ∈ J)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's store reads its current slot `current`.
    (currentOk : ((e.world k).state w).getCurrentSlot config = .ok current)
    -- The signer `v` is honest.
    (honest : v ∈ J)
    -- The message `m` is among the messages sent by event `i`.
    (sent : m ∈ (e.world i).sent)
    -- The message `m` signs the vote `data` of `v`.
    (member : (v, data) ∈ statements config checks anchorState anchorBlock m)
    -- The vote's target epoch is after the call's epoch.
    (later : callEpoch < data.target.epoch)
    -- The vote's slot is before the receiver's current slot.
    (before : data.slot < current) :
    -- Some event `k'` is at or after the start of the call's slot.
    ∃ k', callStart.toNat ≤ (e.world k').time ∧
      -- That event is before event `k`.
      (e.world k').time < (e.world k).time ∧
      -- At that event, the signer may sign the vote with its view and its store.
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        (e.world k').time ((e.world k').view v) ((e.world k').state v) data := by
  obtain ⟨k', -, duty⟩ := e.exists_maySign_of_signed sent member honest
  have dutyCopy := duty
  obtain ⟨_, -, -, -, -, made, -⟩ := dutyCopy
  obtain ⟨_, _, _, _, -, -, -, -, dataOk⟩ := made
  -- The duty slot is after the call's slot, as its epoch is later.
  have slotLt : callSlot < data.slot := by
    have epochLt := UInt64.lt_iff_toNat_lt.mp later
    rw [← callEpochEq, target_epoch_eq_of_getAttestationData dataOk] at epochLt
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochLt
    exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_div_lt_div epochLt)
  -- The signer signs at its deadline, before the next slot starts, so before the store's clock.
  obtain ⟨low, high⟩ := duty_window_of_slot_le start fits callStartOk receiver upToDate currentOk
    honest duty (UInt64.le_of_lt slotLt) before
  exact ⟨k', low, high, duty⟩

/-- A justified checkpoint after the call's epoch descends from the root, given an honest signer. -/
private theorem justified_descends_of_signer {anchor : Store preset fork} {Δ time T : ℕ}
    -- The root, the call's epoch, slot and start, the caller, its event and its block.
    {root : Root} {callEpoch : Epoch} {callSlot : Slot} {callStart : UInt64}
    {u : ValidatorIndex} {n : ℕ} {block : BeaconBlock preset fork}
    -- Honest stores start at the anchor, whose block is at the state's slot, the first of an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- The caller `u` is honest.
    (caller : u ∈ J)
    -- At event `n`, the caller's store holds `block` at `root`.
    (callerHeld : ((e.world n).state u).blocks[root]? = some block)
    -- The time of event `n` is at most `time`.
    (callerTime : (e.world n).time ≤ time)
    -- The call's slot starts at `callStart`.
    (callStartOk : computeTimeAtSlotMs config genesisTimeMs callSlot = .ok callStart)
    -- Event `n` is at the start of the call's slot.
    (timeEq : (e.world n).time = callStart.toNat)
    -- The block is at or before the call's slot.
    (blockLe : block.slot ≤ callSlot)
    -- The call's slot is in the epoch `callEpoch`.
    (callEpochEq : computeEpochAtSlot preset callSlot = callEpoch)
    -- Each up-to-date honest head from the call until before `T` descends from `root`.
    (covers : HonestHeadsCover (e := e) root (e.world n).time T)
    -- The time `T` is at most `time`.
    (high : T ≤ time)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ} {head : ForkChoiceNode} {current : Slot}
    -- Event `k` is at time `T`.
    (atTime : (e.world k).time = T)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The receiver's head is `head`.
    (headOk : ((e.world k).state w).getHead config = .ok head)
    -- The receiver's store reads its current slot `current`.
    (currentOk : ((e.world k).state w).getCurrentSlot config = .ok current)
    -- The receiver's justified epoch is after the call's epoch.
    (later : callEpoch < ((e.world k).state w).justifiedCheckpoint.epoch)
    -- By event `k`, an honest validator has sent a vote for it from a slot before `current`.
    (signer : ∃ v ∈ J, ∃ i, (e.world i).time ≤ (e.world k).time ∧ ∃ m ∈ (e.world i).sent,
      ∃ data, (v, data) ∈ statements config checks anchorState anchorBlock m ∧
        data.target = ((e.world k).state w).justifiedCheckpoint ∧ data.slot < current) :
    -- The receiver's justified checkpoint descends from `root`.
    ((e.world k).state w).isAncestor
      { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or two honest stores hold different blocks at one root, by `time`.
      HonestCollision (e := e) time := by
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  obtain ⟨v, honest, i, -, m, sent, data, member, target, before⟩ := signer
  have laterData : callEpoch < data.target.epoch := target ▸ later
  -- The signer voted for the checkpoint at its duty, after the call and before the store's time.
  obtain ⟨k', low', high', duty⟩ := signer_duty_window start fits callStartOk callEpochEq
    receiver upToDate currentOk honest sent member laterData before
  -- The store holds its justified block, at the end of its head's walk.
  have justifiedKnown : ∃ b, ((e.world k).state w).blocks[
      ((e.world k).state w).justifiedCheckpoint.root]? = some b := by
    exact Store.held_of_isAncestor (Store.isAncestor_getHead headOk)
  -- The first slot of a later epoch is above the call slot, hence above the block.
  have boundaryLe : block.slot.toNat ≤
      ((e.world k).state w).justifiedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have epochLt := UInt64.lt_iff_toNat_lt.mp later
    rw [← callEpochEq] at epochLt
    simp only [computeEpochAtSlot, UInt64.toNat_div] at epochLt
    have blockNat := UInt64.le_iff_toNat_le.mp blockLe
    have below : callSlot.toNat < callSlot.toNat / preset.SLOTS_PER_EPOCH.toNat *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat :=
      Nat.lt_div_mul_add positive
    have above := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.succ_le_of_lt epochLt)
    rw [Nat.succ_mul] at above
    omega
  -- The coverage at that time puts the signer's head above the root.
  --
  -- The checkpoint is that head's block at the start of a later epoch, so it sits above the root.
  --
  -- The store agrees with the signer on that walk, as honest stores agree on blocks.
  exact justified_descends_of_duty anchored start anchorSlot anchorBoundary roots
    caller callerHeld callerTime covers high receiver atTime justifiedKnown boundaryLe honest duty
    target (by omega) high'

/-- A comparable justified block and a kept leaf give the root's viability at one store. -/
private theorem route_of_split {store : Store preset fork} {root : Root}
    -- A list of nodes, such as a filtered tree.
    {nodes : List ForkChoiceNode}
    -- The justified checkpoint descends from `root`.
    (consistent : store.isAncestor { root := store.justifiedCheckpoint.root }
        { root } = .ok true ∨
      -- Or `root` descends from the justified checkpoint.
      store.isAncestor { root } { root := store.justifiedCheckpoint.root } = .ok true)
    -- A root strictly descending from the justified checkpoint has its pending node in `nodes`.
    (leaf : store.isAncestor { root } { root := store.justifiedCheckpoint.root } =
        .ok true →
      root ≠ store.justifiedCheckpoint.root → ({ root } : ForkChoiceNode) ∈ nodes) :
    -- The justified checkpoint descends from `root`.
    store.isAncestor { root := store.justifiedCheckpoint.root } { root } = .ok true ∨
      -- Or the pending node of `root` is in `nodes`.
      ({ root } : ForkChoiceNode) ∈ nodes := by
  rcases consistent with below | above
  · exact .inl below
  by_cases same : root = store.justifiedCheckpoint.root
  · -- The root is the justified block itself, which is its own ancestor.
    left
    have read := above
    unfold Store.isAncestor at read
    obtain ⟨b, found, _⟩ := bind_ok_iff.mp read
    rw [same]
    exact Store.isAncestor_self (node := ⟨store.justifiedCheckpoint.root, .pending⟩)
      (Store.block_ok_iff.mp found)
  · exact .inr (leaf above same)

/-- At a time `T`, the confirmed root of a call is viable, given its coverage before `T`.

A store with the root in its filtered tree is justified at most at the call's epoch.

Otherwise two honest stores collide, or held-state or cross-store evidence holds.

From Gloas, the anchor's registry must leave room up to the horizon.

Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.

That would be a collision of SHAKE256. -/
public theorem Execution.rootViableAt_of_checked [DecidablePred (· ∈ J)]
    {anchor : Store preset fork} {Δ time : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (dutyCtx : DutyCtx (e := e) Δ time) (votes : ValidatedDutyVotes (e := e) time)
    (windows : AssignmentWindowAgreement (e := e) time)
    (fit : config.CommitteeWindowsFit preset)
    -- From PQ the preset has the ring window (`RingWindow.mainnet`, `RingWindow.minimal`).
    (ringWindow : .pq ≤ fork → RingWindow preset)
    -- From PQ each caller's window of an epoch reads and covers its active validators:
    --
    -- an open premise (PQ-FORK).
    (callerWindows : CallerEpochWindowsRead (e := e) time)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (anchorCtx : AnchorCtx (e := e) anchor)
    (sound : Invariant anchorState)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (roots : HeldBlockStateRootsNonzero (e := e) time) (absent : AnchorParentAbsent (e := e) time)
    {u : ValidatorIndex} {n : ℕ}
    (pinned : JustifiedPinnedAt (e := e) anchorEpoch margin 0 time u n)
    (signedAll : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    (quorumDrift : QuorumDriftWithin (e := e) horizon time)
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    (included : TargetIncluded (e := e) time)
    (caller : u ∈ J)
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    {slot : Slot} {begin : UInt64}
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {startRoot root : Root}
    {chain later : List Root} (headOk : ((e.world n).state u).getHead config = .ok head)
    (rollover : CallRolloverRead (e := e) u n head.root time)
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      startRoot root)
    (walked : ((e.world n).state u).getAncestorRoots head.root startRoot =
      .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent ((e.world n).state u) (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) config head.root (chain ++ [root]))
    (startCovers : HonestHeadsCover (e := e) startRoot (e.world n).time (time + 1))
    (holds : HonestHoldsFrom (e := e) root (e.world n).time time)
    (T : ℕ) (low : (e.world n).time ≤ T) (high : T ≤ time)
    (covers : HonestHeadsCover (e := e) root (e.world n).time T)
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon) :
    (RootViableAt (e := e) root T (computeEpochAtSlot preset slot) ∨
      HonestCollision (e := e) time ∨
      HeldStateFinalityEvidence (e := e) pre time ∨
        CrossStoreJustifiedEvidence (e := e) pre time) ∨
    -- Or two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr collision
  have keys : NoLegacyKeyCollision pre := collision
  refine .inl ?_
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  by_cases collide : HonestCollision (e := e) time
  · exact .inr (.inl collide)
  by_cases evidence : HeldStateFinalityEvidence (e := e) pre time
  · exact .inr (.inr (.inl evidence))
  by_cases cross : CrossStoreJustifiedEvidence (e := e) pre time
  · exact .inr (.inr (.inr cross))
  left
  intro w receiver k nodes hd atTime upToDate hdOk tree
  have callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  by_cases early : ((e.world k).state w).justifiedCheckpoint.epoch ≤ computeEpochAtSlot preset slot
  · -- An early checkpoint is comparable with the root, and a strict descent keeps the root.
    have atSlot : ∃ slot begin, ((e.world n).state u).getCurrentSlot config = .ok slot ∧
        computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
        (e.world n).time = begin.toNat := ⟨slot, begin, slotOk, beginOk, timeEq⟩
    have route := ((e.justified_comparable_of_checked anchored sound anchorSlot anchorBoundary
      start slots fits windows parameters incrementPositive anchorEpochOk bounded roots
      absent genesis pre possessed heldEarly enough terminal pinned signedAll caller callerUpToDate
          atSlot
      headOk callerEpochOk inputs low high startCovers covers holds receiver atTime upToDate hdOk
      early).resolve_right keys).resolve_right (not_or.mpr ⟨collide, cross⟩)
    refine (route_of_split route fun above different => ?_).imp_right fun inTree => ⟨inTree, early⟩
    exact ((e.rootInFilteredTree_of_checked pre possessed ⟨sync, slots, admitted, fits, prompt⟩
        votes windows fit ringWindow callerWindows ring
        ⟨anchored, anchorSlot, anchorBoundary, start⟩ sound anchorEpochOk bounded
        room roots
        absent pinned signedAll quorumDrift unslashed terminal anchorGenesis
        parameters genesis heldEarly enough included caller callerUpToDate atSlot headOk
        rollover inputs walked realized realizedHead low high startCovers covers receiver atTime
        upToDate tree above different).resolve_right keys).resolve_right
        (not_or.mpr ⟨collide, not_or.mpr ⟨evidence, cross⟩⟩)
  · -- A late checkpoint has an honest signer, which puts it above the root.
    have late : computeEpochAtSlot preset slot <
        ((e.world k).state w).justifiedCheckpoint.epoch := UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_not_le fun h => early (UInt64.le_iff_toNat_le.mpr h))
    have forward := e.forwardReachable
      (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored)
    obtain ⟨current, currentOk, -, -⟩ := (forward k w receiver).slots_le_current slots
      (UInt64.le_of_eq anchorSlot)
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
    have anchorLt : anchorEpoch < ((e.world k).state w).justifiedCheckpoint.epoch := by
      have callEpochs := (inputs.2.2.2.2.2 _ callerEpochOk).2
      rw [← anchorEpochOk, anchorRun.justifiedCheckpointOk]
      exact UInt64.lt_trans callEpochs late
    have signer := signedAll w receiver k current (Nat.zero_le _) (atTime ▸ high) upToDate
      currentOk anchorLt
    obtain ⟨block, callerHeld⟩ : ∃ b, ((e.world n).state u).blocks[root]? = some b := by
      exact Store.held_of_isAncestor inputs.2.1
    obtain ⟨callerCurrent, callerCurrentOk, callerBlocks, -⟩ :=
      (forward n u caller).slots_le_current slots (UInt64.le_of_eq anchorSlot)
    rw [slotOk, Except.ok.injEq] at callerCurrentOk
    subst callerCurrentOk
    exact .inl ((justified_descends_of_signer anchorCtx fit.positive
      fits roots caller callerHeld (low.trans high) beginOk timeEq
      (callerBlocks root block callerHeld) rfl covers high receiver atTime upToDate hdOk
      currentOk late signer).resolve_right collide)

/-- At a time `T`, the confirmed root of a call is viable, given its coverage before `T`.

A store with the root in its filtered tree is justified at most at the call's epoch.

Otherwise two honest stores collide, or evidence holds.

The evidence is historical direct-safety, held-state or cross-store.

The caller's head read at each rollover is derived, not assumed.

From Gloas, the anchor's registry must leave room up to the horizon.

Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.

That would be a collision of SHAKE256. -/
public theorem Execution.rootViableAt_of_checked_or_evidence [DecidablePred (· ∈ J)]
    {anchor : Store preset fork} {Δ time : ℕ} {anchorEpoch horizon : Epoch} {margin : ℕ}
    {g : ForkedBeaconState preset} (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (dutyCtx : DutyCtx (e := e) Δ time) (votes : ValidatedDutyVotes (e := e) time)
    (windows : AssignmentWindowAgreement (e := e) time)
    (fit : config.CommitteeWindowsFit preset)
    -- From PQ the preset has the ring window (`RingWindow.mainnet`, `RingWindow.minimal`).
    (ringWindow : .pq ≤ fork → RingWindow preset)
    -- From PQ each caller's window of an epoch reads and covers its active validators:
    --
    -- an open premise (PQ-FORK).
    (callerWindows : CallerEpochWindowsRead (e := e) time)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (anchorCtx : AnchorCtx (e := e) anchor)
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (roots : HeldBlockStateRootsNonzero (e := e) time) (absent : AnchorParentAbsent (e := e) time)
    {u : ValidatorIndex} {n : ℕ}
    (pinned : JustifiedPinnedAt (e := e) anchorEpoch margin 0 time u n)
    (signedAll : JustifiedHonestlySigned (e := e) anchorEpoch 0 time)
    (quorumDrift : QuorumDriftWithin (e := e) horizon time)
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (parameters : DirectSafety.Parameters preset) (genesis : Genesis config checks g)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    (included : TargetIncluded (e := e) time)
    -- The caller's head read rests on the proposer-score bound.
    --
    -- Before Gloas it also rests on the active-stake ceiling.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- From Gloas it also rests on the head-weight bundle and on each weak-head weight.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) time)
    (caller : u ∈ J)
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    {slot : Slot} {begin : UInt64}
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot)
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : (e.world n).time = begin.toNat)
    {fcr : FastConfirmationStore} {head : ForkChoiceNode} {startRoot root : Root}
    {chain later : List Root} (headOk : ((e.world n).state u).getHead config = .ok head)
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr head
      startRoot root)
    (walked : ((e.world n).state u).getAncestorRoots head.root startRoot =
      .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent ((e.world n).state u) (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) config head.root (chain ++ [root]))
    (startCovers : HonestHeadsCover (e := e) startRoot (e.world n).time (time + 1))
    (holds : HonestHoldsFrom (e := e) root (e.world n).time time)
    (T : ℕ) (low : (e.world n).time ≤ T) (high : T ≤ time)
    (covers : HonestHeadsCover (e := e) root (e.world n).time T)
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From PQ the preset's seed lookahead keeps attesting sets well formed.
    (lookahead : .pq ≤ fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    (RootViableAt (e := e) root T (computeEpochAtSlot preset slot) ∨
      HonestCollision (e := e) time ∨
      HistoricalDirectSafetyEvidence (e := e) pre time ∨
        HeldStateFinalityEvidence (e := e) pre time ∨
          CrossStoreJustifiedEvidence (e := e) pre time) ∨
    -- Or two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr collision
  have keys : NoLegacyKeyCollision pre := collision
  refine .inl ?_
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  have sound := (DirectSafety.run_justified_separated pre genesis).1
  rcases (e.callRolloverRead_or_evidence dutyCtx votes anchorCtx
      (anchorEpochOk ▸ signedAll) roots absent bounded parameters genesis
      pre possessed heldEarly enough terminal ceiling scoreFits fit.seeds caller n head.root room
      weights supply lookahead ringWindow (fun _ => fit)).resolve_right keys with
    rollover | collision | historical
  · rcases (e.rootViableAt_of_checked pre possessed dutyCtx votes
      windows fit
        ringWindow callerWindows ring incrementPositive anchorCtx sound anchorEpochOk bounded
        roots absent pinned signedAll quorumDrift unslashed terminal anchorGenesis parameters
        genesis heldEarly enough included caller callerUpToDate slotOk beginOk timeEq headOk
        rollover inputs walked realized realizedHead startCovers holds T low high covers room
        ).resolve_right keys with
      viable | collision | held | cross
    · exact .inl viable
    · exact .inr (.inl collision)
    · exact .inr (.inr (.inr (.inl held)))
    · exact .inr (.inr (.inr (.inr cross)))
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inl historical))

/-- From PQ an up-to-date honest receiver near a parent reads its committee window after it.

The receiver's head covers the parent, and its store epoch is at most two after the parent's.

The window runs from the slot after the parent to the slot before the receiver's current slot.

This holds at times from the call to `time`.

From PQ the committees of a slot come from a shuffling source (`Store.getSlotCommittee`).

That source is the head's ancestor at the slot, processed to the start of the slot's epoch.

`RingStore` holds the set of that epoch.

No theorem shows that the processing succeeds unconditionally, so this is an assumption on the run.

`HeldHeadAdvanceInputs.receiverCommitteeWindowsRead` (L3) derives it from the held-head advance.
-/
@[expose] public def ReceiverCommitteeWindowsRead (parentRoot : Root) (parent : BeaconBlock preset
  fork)
    (call time : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k (head : ForkChoiceNode) (current first last : Slot) (epoch : Epoch),
    (e.world call).time ≤ (e.world k).time → (e.world k).time ≤ time →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getHead config = .ok head →
    ((e.world k).state w).isAncestor head ⟨parentRoot, .pending⟩ = .ok true →
    ((e.world k).state w).getCurrentSlot config = .ok current →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    addChecked parent.slot 1 = .ok first → subChecked current 1 = .ok last → .pq ≤ fork →
    ∃ participants,
      ((e.world k).state w).getCommitteesBetweenSlots config head.root first last = .ok participants

/-- The windows read up to a time also read up to an earlier one. -/
public theorem ReceiverCommitteeWindowsRead.mono {parentRoot : Root}
    {parent : BeaconBlock preset fork} {call time earlier : ℕ}
    (read : ReceiverCommitteeWindowsRead (e := e) parentRoot parent call time)
    (le : earlier ≤ time) : ReceiverCommitteeWindowsRead (e := e) parentRoot parent call earlier :=
  fun w hw k head current first last epoch low high =>
    read w hw k head current first last epoch low (high.trans le)

/-- From PQ the caller's shuffling sources advance through each near receiver's window. -/
@[expose] public def NearWindowCounts (parentRoot : Root) (parent : BeaconBlock preset fork)
    (u : ValidatorIndex) (call : ℕ) (callerHead : Root) (time : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k (head : ForkChoiceNode) (current first last : Slot) (epoch : Epoch),
    (e.world call).time ≤ (e.world k).time → (e.world k).time ≤ time →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getHead config = .ok head →
    ((e.world k).state w).isAncestor head ⟨parentRoot, .pending⟩ = .ok true →
    ((e.world k).state w).getCurrentSlot config = .ok current →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    addChecked parent.slot 1 = .ok first → subChecked current 1 = .ok last → .pq ≤ fork →
    ((e.world call).state u).ShufflingSourcesAdvance config callerHead first last

/-- The caller reads up to a time also hold up to an earlier one. -/
public theorem NearWindowCounts.mono {parentRoot : Root} {parent : BeaconBlock preset fork}
    {u : ValidatorIndex} {call : ℕ} {callerHead : Root} {time earlier : ℕ}
    (counts : NearWindowCounts (e := e) parentRoot parent u call callerHead time)
    (le : earlier ≤ time) :
    NearWindowCounts (e := e) parentRoot parent u call callerHead earlier :=
  fun w hw k head current first last epoch low high =>
    counts w hw k head current first last epoch low (high.trans le)

/-- The caller windows read up to a time also read up to an earlier one. -/
public theorem CallerEpochWindowsRead.mono {time earlier : ℕ}
    (read : CallerEpochWindowsRead (e := e) time) (le : earlier ≤ time) :
    CallerEpochWindowsRead (e := e) earlier :=
  fun u hu k hd headState epoch next first last boundary low =>
    read u hu k hd headState epoch next first last boundary (low.trans le)

/-- Before PQ the caller windows premise says nothing. -/
public theorem callerEpochWindowsRead_of_lt {time : ℕ} (before : fork < .pq) :
    CallerEpochWindowsRead (e := e) time :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pq => absurd pq (Nat.not_le_of_lt before)

/-- From PQ a bound `B` on the caller's voters of the source that a near honest receiver loses.

Take each up-to-date receiver whose head descends from the parent and whose reads succeed.

Each such receiver is taken at times from the call to `time`, with the guards of `NearWindowCounts`.

The bound is on SourceWindowMargin's `voterLossIn` on that receiver's window.

`B` is fixed before the receivers.

The caller's margin pays `2 * B` out of its slack (`surplus_of_charged`).

Under its hypotheses, `voterLossIn_le_voterLossBound` is one possible discharge. -/
@[expose] public def VoterLossWithin (parentRoot : Root) (parent : BeaconBlock preset fork)
    (u : ValidatorIndex) (call : ℕ) (source : BeaconState preset fork) (B time : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k (head : ForkChoiceNode) (current first last : Slot) (epoch : Epoch),
    (e.world call).time ≤ (e.world k).time → (e.world k).time ≤ time →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ((e.world k).state w).getHead config = .ok head →
    ((e.world k).state w).isAncestor head ⟨parentRoot, .pending⟩ = .ok true →
    ((e.world k).state w).getCurrentSlot config = .ok current →
    ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
    epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2 →
    addChecked parent.slot 1 = .ok first → subChecked current 1 = .ok last →
    ∀ window, ((e.world k).state w).getCommitteesBetweenSlots config head.root first last =
      .ok window →
    voterLossIn ((e.world call).state u) ((e.world k).state w) config source window ≤ B

/-- The loss bound up to a time also holds up to an earlier one. -/
public theorem VoterLossWithin.mono {parentRoot : Root} {parent : BeaconBlock preset fork}
    {u : ValidatorIndex} {call : ℕ} {source : BeaconState preset fork} {B time earlier : ℕ}
    (loss : VoterLossWithin (e := e) parentRoot parent u call source B time)
    (le : earlier ≤ time) : VoterLossWithin (e := e) parentRoot parent u call source B earlier :=
  fun w hw k head current first last epoch low high =>
    loss w hw k head current first last epoch low (high.trans le)

/-- Before PQ no vote needs the premise on active voters. -/
public theorem activeVoters_of_beforePq {parentRoot : Root} {first last : ℕ} (before : fork < .pq) :
    ActiveVotersInHeadWindow (e := e) parentRoot first last := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pq
  exact absurd pq (Nat.not_le_of_lt before)

/-- The premise on active voters up to a time also holds up to an earlier one. -/
public theorem ActiveVotersInHeadWindow.mono {parentRoot : Root} {first last earlier : ℕ}
    (active : ActiveVotersInHeadWindow (e := e) parentRoot first last) (le : earlier ≤ last) :
    ActiveVotersInHeadWindow (e := e) parentRoot first earlier :=
  fun w hw k low high => active w hw k low (high.trans le)

/-- The root is on every up-to-date honest head chain from the call up to the time.

The alternatives are a block collision of honest stores and historical direct-safety evidence.

Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.

That would be a collision of SHAKE256. -/
public theorem Execution.honestHeadsCover_of_viableAt [DecidablePred (· ∈ J)] {Δ : ℕ}
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ}
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes (e := e) time)
    (dutyCtx : DutyCtx (e := e) Δ time) (windows : AssignmentWindowAgreement (e := e) time)
    {n : ℕ} {block : BeaconBlock preset fork}
    (membership : VotersInHeadWindow (e := e) block.parentRoot (e.world n).time time)
    {anchor : Store preset fork}
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that valid blocks keep, and the caller `u` is honest.
    (sound : Invariant anchorState) {u : ValidatorIndex} (caller : u ∈ J)
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, ((e.world n).state u).getHead config = .ok node ∧ node.root = head)
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : (e.world n).time = begin.toNat)
    (blockOk : ((e.world n).state u).block root = .ok block)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots config head source first
      last = .ok maximum)
    (parentParticipantsOk : ((e.world n).state u).getCommitteesBetweenSlots config head first
      beforeBlock = .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryIndexable)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The score of the pending node of `root` in the tally of `source` is `support`.
    (supportOk : ((e.world n).state u).scoreFromTally (((e.world n).state u).tallyVotes source)
      { root } = .ok support)
    (discountOk : ((e.world n).state u).computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : ((e.world n).state u).getAdversarialWeight config head source root =
      .ok adversary)
    -- The margin pays twice the receivers' voter loss bound `B` on top of the drift's `shift`.
    {B : ℕ}
    (chargedMargin : maximum.toNat + boost.toNat + 2 * adversary.toNat + (shift + 2 * B) <
      discount.toNat + 2 * support.toNat)
    (callerTime : (e.world n).time ≤ time)
    (sourceReads : SourceWindowReadsAbove (e := e) block.parentRoot parent n time source)
    (drift : WindowMarginDriftNear (e := e) block.parentRoot parent n time checkpoint source
      shift)
    {finish : Slot} {exitAllowance : ℕ}
    -- The window reserve and the receivers' exits read one reserve value.
    (reserve : SourceWindowReserveWith (J := J) (config := config) ((e.world n).state u) head
      source first finish exitAllowance)
    {x : ValidatorIndex} (reference : x ∈ J) {m : ℕ} (referenceTime : time ≤ (e.world m).time)
    (referenceUpToDate : UpToDate config checks sources (e.world m).time ((e.world m).view x)
      ((e.world m).state x))
    {referenceSlot : Slot}
    (referenceSlotOk : ((e.world m).state x).getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    (headDescends : ((e.world n).state u).isAncestor { root := head } { root } = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : ((e.world n).state u).isAncestor { root := block.parentRoot }
      { root := historical } = .ok true)
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (historyCovers : HonestHeadsCover (e := e) historical epochStartTime.toNat (e.world n).time)
    (absent : AnchorParentAbsent (e := e) time)
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    -- The viability of the root at a time may read its coverage at every earlier time.
    {bound : Epoch}
    (viableAt : ∀ T, (e.world n).time ≤ T → T ≤ time →
      HonestHeadsCover (e := e) root (e.world n).time T → RootViableAt (e := e) root T bound)
    -- Near receivers justified by that bound read the source checkpoint.
    (reads : NearJustifiedReadsSource (e := e) block.parentRoot parent n time checkpoint bound)
    (exits : ReceiverWindowExitsNearWith (e := e) (computeEpochAtSlot preset parent.slot) source
      first (e.world n).time time exitAllowance)
    (late : LateDutyMajority (e := e) (computeEpochAtSlot preset parent.slot)
      (e.world n).time time)
    -- From Gloas, the anchor's registry must leave room up to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From PQ the preset has the ring window (`RingWindow.mainnet`, `RingWindow.minimal`).
    (ringWindow : .pq ≤ fork → RingWindow preset)
    -- From PQ the near receivers' committee windows read, an open assumption on the run.
    (windowsRead : .glamsterdam ≤ fork →
      ReceiverCommitteeWindowsRead (e := e) block.parentRoot parent n time)
    -- From PQ SourceWindowMargin's reads of the near windows' counts.
    (counts : .pq ≤ fork →
      NearWindowCounts (e := e) block.parentRoot parent u n head time)
    -- From PQ the receivers lose at most `B` of the caller's voters of the source.
    (lossBound : .pq ≤ fork → VoterLossWithin (e := e) block.parentRoot parent u n source B time) :
    (HonestHeadsCover (e := e) root (e.world n).time (time + 1) ∨
      HonestCollision (e := e) time ∨
      HistoricalDirectSafetyEvidence (e := e) pre time) ∨
    -- Or two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr collision
  have keys : NoLegacyKeyCollision pre := collision
  refine .inl ?_
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  classical
  have margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat := by omega
  have positive := fit.positive
  by_cases clear : HonestCollision (e := e) time
  · exact .inr (.inl clear)
  -- The same-store finalized family, or the evidence alternative, once for the horizon.
  rcases (e.finalizedFamily_or_historical_evidence anchored start sound anchorSlot
      anchorBoundary
      slots bounded roots absent parameters genesis pre possessed heldEarly enough terminal caller
      callerTime
    ).resolve_right keys with family | evidence
  swap
  · exact .inr (.inr evidence)
  have callerHeld : ((e.world n).state u).blocks[root]? = some block :=
    Store.block_ok_iff.mp blockOk
  -- The parent sits below the block, so the block's slot is positive.
  have callerLower := (e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored)
    n u caller).parentsBelow (UInt64.le_of_eq anchorSlot) (absent u caller n callerTime)
  have parentBelow := callerLower root block parent callerHeld (Store.block_ok_iff.mp parentOk)
  have blockPositive : 0 < block.slot.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp parentBelow
    omega
  -- Honest registries stay within the limit, from the anchor's room from Gloas.
  have registries := honestRegistries_of_gated fun gloas => e.honestRegistries_of_room slots gloas
    anchored start (UInt64.le_of_eq anchorSlot) sound bounded (room gloas)
  -- From PQ the anchor holds its ring window, as the run to it starts at genesis, before PQ.
  have anchorRing : .pq ≤ fork → RingHolds anchorState (getCurrentEpoch anchorState).toNat :=
    fun pq => pre.ringHolds (ringWindow pq).1 (ringWindow pq).2
      (.of_lt (by rw [genesis.phase0]; decide) _ _)
  -- The caller's margin puts the block before the caller's slot: some supporter's vote counts.
  have callerForward := e.forwardReachable
    (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored) n u caller
  obtain ⟨callerSlot, callerSlotOk, callerBlocks, -⟩ :=
    callerForward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  rw [slotOk, Except.ok.injEq] at callerSlotOk
  subst callerSlotOk
  have notFuture := callerBlocks root block callerHeld
  have rootEarly : block.slot < slot := by
    refine UInt64.lt_of_le_of_ne notFuture fun atSlot => ?_
    have zero : support.toNat = 0 := by
      obtain ⟨balances, read⟩ :=
        ((e.world n).state u).forkChoiceBalances_ok_of_getAttestationScore supportOk
      rw [((e.world n).state u).getAttestationScore_toNat_eq_sum read supportOk]
      have uncounted : ∀ index, ((e.world n).state u).voteCountsFor ⟨root, .pending⟩ index =
          false := fun index => Bool.eq_false_iff.mpr fun counts => UInt64.lt_irrefl _
        (atSlot ▸ callerForward.votesHaveOrigins.slot_lt_of_voteCountsFor slotOk callerHeld counts)
      simp [uncounted]
    have discountLe := UInt64.le_iff_toNat_le.mp
      (Store.computeEmptySlotSupportDiscount_le blockOk parentOk firstOk lastOk maximumOk
        discountOk notFuture)
    omega
  have started : e.startTime ≤ (e.world n).time := by
    have le := e.monotone_time (Nat.zero_le n)
    simpa [Execution.world_zero, World.initial] using le
  -- The time induction; each step is the historical-anchor step or the duty-epoch step.
  have result := cover_of_steps (e := e) (root := root) (first := (e.world n).time) (last := time)
    (P := HonestCollision (e := e) time ∨
      HistoricalDirectSafetyEvidence (e := e) pre time)
    (fun T low high covers w receiver k receiverHead atTime upToDate receiverHeadOk => by
      obtain ⟨nodes, _, tree, _⟩ := Store.getHead_leaf receiverHeadOk
      have lowK : (e.world n).time ≤ (e.world k).time := atTime ▸ low
      have highK : (e.world k).time ≤ time := atTime ▸ high
      have routeBound := viableAt T low high covers w receiver k nodes receiverHead atTime
        upToDate receiverHeadOk tree
      have route := routeBound.imp_right And.left
      rcases known_or_collision_of_viable anchored start caller receiver callerHeld tree route with
        known | ⟨r, evidence, searched⟩
      swap
      · exact .inr (.inl ⟨u, caller, w, receiver, n, k, callerTime, highK, r, evidence, searched⟩)
      -- A root below the justified block is below the head, with no read.
      obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
      by_cases settled : ((e.world k).state w).isAncestor
          ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true
      · exact .inl (Store.isAncestor_trans justifiedFound known
          (Store.isAncestor_getHead receiverHeadOk) settled)
      obtain ⟨current, receiverEpoch, receiverLast, currentOk, receiverEpochOk, receiverLastOk,
        blockLe⟩ := receiver_clock_reads anchored start anchorSlot slots receiver k known
          blockPositive
      -- The receiver's clock is at or past the caller's, so the block is before its slot.
      have slotLe := e.currentSlot_le_of_time_le start caller receiver lowK upToDate slotOk
        currentOk
      -- Otherwise the root is a viable strict descendant of the justified block.

      -- So the head read the justified state.

      -- From Gloas the justified block is then older than the previous slot.
      have viable := route.resolve_left settled
      have notJustified : (⟨root, .pending⟩ : ForkChoiceNode) ≠
          ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ := fun same => settled (by
        rw [same]
        exact Store.isAncestor_self (node := ⟨_, .pending⟩) justifiedFound)
      have justifiedEarly : .glamsterdam ≤ fork → ∃ current justifiedBlock,
          ((e.world k).state w).getCurrentSlot config = .ok current ∧
          ((e.world k).state w).blocks[((e.world k).state w).justifiedCheckpoint.root]? =
            some justifiedBlock ∧ justifiedBlock.slot.toNat + 1 < current.toNat := by
        intro gloas
        have closed := Store.filterNodeTree_closed (T := Store.nodeTree (store :=
            (e.world k).state w) ((e.reachable (fun a ha => (start a ha) ▸
            Store.Reachable.anchor anchored) k w receiver).parentsBelow (UInt64.le_of_eq anchorSlot)
            (absent w receiver k highK))) (·.toModel) tree
          fun _ _ _ ok _ mem => Store.isChild_of_mem_getNodeChildren gloas ok mem
        have above := Models.ForkChoice.BlockTree.payloadTree_ancestor_fst (closed _ viable).1
        have strict := above.height_lt fun same => notJustified (by
          simp only [ForkChoiceNode.toModel] at same
          rw [Option.some.inj same])
        change (Store.blockTree _).height (some _) < (Store.blockTree _).height (some root)
          at strict
        rw [Store.blockTree_height_of justifiedFound, Store.blockTree_height_of known] at strict
        have := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_lt_of_le rootEarly slotLe)
        exact ⟨current, justifiedBlock, currentOk, justifiedFound, by omega⟩
      obtain ⟨state, lazyOk⟩ := Store.checkpointState_justified_of_getHead tree
        receiverHeadOk viable notJustified justifiedEarly
      -- From PQ the anchor, reached from genesis, is at the upgrade epoch or later.
      --
      -- So the receiver holds the state that its lazy read gives.
      have stateOk := ((e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored)
        k w receiver).getCheckpointState_justified (pre.pqForkEpoch_le genesis)).symm.trans lazyOk
      -- The receiver's head holds its state, so each window before the current slot reads.
      obtain ⟨headBlock, headFound, -⟩ := Store.slot_le_of_isAncestor justifiedFound
        (Store.isAncestor_getHead receiverHeadOk)
      obtain ⟨headState, headStateFound, -, -⟩ :=
        (e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w
          receiver).blockStatesFromParents headFound
      have receiverParent : ((e.world k).state w).isAncestor receiverHead
          ⟨block.parentRoot, .pending⟩ = .ok true :=
        parentCovers T low (by omega) w receiver k receiverHead atTime upToDate receiverHeadOk
      -- Both steps conclude at time `T`; their alternatives also hold at the horizon.
      suffices atStep : (((e.world k).state w).isAncestor receiverHead ⟨root, .pending⟩ = .ok true ∨
          ∃ a ∈ J, ∃ b ∈ J, ∃ i j, (e.world i).time ≤ T ∧ (e.world j).time ≤ T ∧
            ∃ r evidence, Store.findBlockCollision ((e.world i).state a) ((e.world j).state b)
              [r] = some evidence) ∨
          HistoricalDirectSafetyEvidence (e := e) pre T by
        rcases atStep with (ancestor | ⟨a, ha, b, hb, i, j, hi, hj, rest⟩) |
            ⟨w', hw', i, j, ij, hj, rest⟩
        · exact .inl ancestor
        · exact .inr (.inl ⟨a, ha, b, hb, i, j, by omega, by omega, rest⟩)
        · exact .inr (.inr ⟨w', hw', i, j, ij, by omega, rest⟩)
      by_cases nearParent : receiverEpoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2
      · -- Historical-anchor step at time `T`.
        have lastLt : receiverLast < current := by
          have h1 := (subChecked_ok_iff.mp receiverLastOk).2
          have := UInt64.le_iff_toNat_le.mp blockLe
          simp only [UInt64.toNat_one] at h1
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        have beforeLt : beforeBlock < current := by
          have h1 := (subChecked_ok_iff.mp beforeOk).2
          have := UInt64.le_iff_toNat_le.mp blockLe
          simp only [UInt64.toNat_one] at h1
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        -- The receiver's window after the parent reads:
        --
        -- before PQ from its held head state, from PQ by the open premise.
        obtain ⟨window, windowOk⟩ : ∃ window, ((e.world k).state w).getCommitteesBetweenSlots
            config receiverHead.root first receiverLast = .ok window := by
          by_cases pq : Fork.pq ≤ fork
          · exact windowsRead (Nat.le_trans (by decide) pq) w receiver k receiverHead current
              first receiverLast receiverEpoch lowK highK upToDate receiverHeadOk receiverParent
              currentOk receiverEpochOk nearParent firstOk receiverLastOk pq
          · exact Store.getCommitteesBetweenSlots_exists fit
              (Store.blockState_ok_iff.mpr headStateFound)
              ((registries w receiver k highK).1 _ headState headStateFound)
              (Nat.lt_of_not_le pq) currentOk lastLt
        -- The window up to the slot before the block is a prefix: each of its slots reads.
        obtain ⟨participants, participantsOk⟩ : ∃ participants,
            ((e.world k).state w).getCommitteesBetweenSlots config receiverHead.root first
              beforeBlock = .ok participants := by
          have beforeLe : beforeBlock ≤ receiverLast := by
            have h1 := (subChecked_ok_iff.mp beforeOk).2
            have h2 := (subChecked_ok_iff.mp receiverLastOk).2
            have := UInt64.le_iff_toNat_le.mp blockLe
            simp only [UInt64.toNat_one] at h1 h2
            exact UInt64.le_iff_toNat_le.mpr (by omega)
          refine Store.getCommitteesBetweenSlots_ok_of_slots
            (Uint64.addChecked_of_lt (by
              have := UInt64.lt_iff_toNat_lt.mp beforeLt
              have := current.toNat_lt
              simp only [UInt64.toNat_one]
              omega)) fun slot low high => ?_
          exact Store.getSlotCommittee_ok_of_getCommitteesBetweenSlots windowOk low
            (UInt64.le_iff_toNat_le.mpr ((UInt64.le_iff_toNat_le.mp high).trans
              (UInt64.le_iff_toNat_le.mp beforeLe)))
        -- Both forks bound the receiver's proposer score by its current active stake.
        obtain ⟨score, scoreOk⟩ : ∃ score, computeProposerScore config state = .ok score := by
          by_cases pq : Fork.pq ≤ fork
          · have reachable := e.reachable
              (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w receiver
            obtain ⟨_, read⟩ := reachable.forkChoiceBalances_of_checkpointState ringWindow
              anchorRing stateOk
            exact Store.proposerScore_of_active_bound pq scoreFits positive
              ((registries w receiver k highK).2 state stateOk) read
              (ceiling w receiver k _ state highK stateOk)
          · exact computeProposerScore_exists (Nat.lt_of_not_le pq) scoreFits positive
              ((registries w receiver k highK).2 state stateOk)
              (ceiling w receiver k _ state highK stateOk)
        have lastLe : receiverLast ≤ finish :=
          e.previousSlot_le_of_time_le start receiver reference (highK.trans referenceTime)
            referenceUpToDate currentOk referenceSlotOk receiverLastOk finishOk
        have finality := receiverFinality_of_viable anchored start anchorSlot absent
          family receiver highK known tree route
        have step := (e.isAncestor_getHead_of_historical_anchor_with positive
          minLookahead maxLookahead ring (time := T)
          half (fun v hv s c d a dt b dl => votes v hv s c d a dt b (by omega))
          ⟨sync, slots, fun v hv w hw i j hj => admitted v hv w hw i j (by omega), fits,
            prompt.of_le high⟩
          (fun w hw j hj => windows w hw j (by omega))
          (fun w hw j lo hj => membership w hw j lo (by omega))
          anchorCtx sound caller callerUpToDate headNode slotOk
          beginOk timeEq blockOk parentOk sourceOk boostOk firstOk lastOk beforeOk maximumOk
          parentParticipantsOk registry aligned increment supportOk discountOk adversaryOk
          chargedMargin low
          (sourceReads.of_le (by omega))
          (drift.of_le (by omega)) (reads.of_le (by omega) clear)
          (receiverLast := receiverLast)
          (fun lo hi ps a b c => reserve lo hi ps a b (UInt64.le_trans c lastLe))
          (fun w hw j ep hj => bounded w hw j ep (by omega))
          (fun w hw j hj => roots w hw j (by omega))
          (fun w hw j st hj => unslashed w hw j st (by omega))
          (fun w hw j c st hj => ceiling w hw j c st (by omega))
          parameters genesis pre possessed
          (fun w hw j hj => heldEarly w hw j (by omega))
          (fun w hw j hj => enough w hw j (by omega))
          (fun w hw j hj => terminal w hw j (by omega))
          covers headDescends historicalBelow callerEpochOk historicalEpochOk near epochStartOk
          epochStartTimeOk historyCovers receiver atTime upToDate known finality receiverHeadOk
          receiverParent stateOk currentOk receiverEpochOk nearParent receiverLastOk windowOk
          scoreOk participantsOk
          (exits w receiver k receiverHead current receiverLast receiverEpoch lowK highK upToDate
            receiverHeadOk currentOk receiverLastOk receiverEpochOk nearParent)
          (fun a ha i hi => absent a ha i (by omega)) tree routeBound
          (fun gloas => fun a ha i hi => registries a ha i (by omega)) ringWindow
          (fun _ => fit)
          (fun pq => counts pq w receiver k receiverHead current first receiverLast receiverEpoch
            lowK highK upToDate receiverHeadOk receiverParent currentOk receiverEpochOk nearParent
            firstOk receiverLastOk pq)
          (by
            by_cases pq : Fork.pq ≤ fork
            · exact lossBound pq w receiver k receiverHead current first receiverLast receiverEpoch
                lowK highK upToDate receiverHeadOk receiverParent currentOk receiverEpochOk
                nearParent firstOk receiverLastOk window windowOk
            · rw [voterLossIn_of_lt (Nat.lt_of_not_le pq)]
              exact Nat.zero_le _)).resolve_right keys
        exact step
      · -- Duty-epoch step at time `T`, with the late majority's complete epoch after the call.
        obtain ⟨epoch, epochBegin, epochNext, beginTime, endTime, beginOk', nextOk, beginTimeOk,
          endTimeOk, fresh, complete, majority⟩ :=
          late w receiver k receiverEpoch state lowK highK upToDate receiverEpochOk (by omega)
            stateOk
        -- The late epoch starts after the call, whose slot holds the root above the anchor.
        --
        -- From PQ the anchor, reached from genesis, is in the upgrade epoch or later.
        have lateUpgraded : .pq ≤ fork →
            config.IZAR_FORK_EPOCH ≤ computeEpochAtSlot preset epochBegin := by
          intro pq
          have upgraded : config.IZAR_FORK_EPOCH ≤ computeEpochAtSlot preset anchorBlock.slot := by
            rw [anchorSlot]
            exact pre.pqForkEpoch_le genesis pq
          have anchorLe := UInt64.le_iff_toNat_le.mp (UInt64.le_trans
            (callerForward.reachable.anchorSlot_le (UInt64.le_of_eq anchorSlot) callerHeld)
            notFuture)
          obtain ⟨callTime, callTimeOk, callTimeEq, -⟩ :=
            exists_timeAtSlotMs_of_le (UInt64.le_refl slot) beginOk
          obtain ⟨lateTime, lateTimeOk, lateTimeEq, -⟩ :=
            exists_timeAtSlotMs_of_le (UInt64.le_refl epochBegin) beginTimeOk
          rw [beginOk, Except.ok.injEq] at callTimeOk
          rw [beginTimeOk, Except.ok.injEq] at lateTimeOk
          subst callTimeOk lateTimeOk
          have slotLe : slot.toNat ≤ epochBegin.toNat :=
            Nat.le_of_mul_le_mul_right (by omega) (UInt64.lt_iff_toNat_lt.mp slots)
          exact UInt64.le_trans upgraded (by
            simpa only [computeEpochAtSlot, UInt64.le_iff_toNat_le, UInt64.toNat_div] using
              Nat.div_le_div_right (Nat.le_trans anchorLe slotLe))
        have step := (e.isAncestor_getHead_of_duty_epoch_or_accountable
          (first := (e.world n).time) (time := T)
          ⟨sync, slots, fun v hv w hw i j hj => admitted v hv w hw i j (by omega), fits,
            prompt.of_le high⟩
          ⟨anchored, anchorSlot, anchorBoundary, start⟩ sound started
          parameters genesis pre possessed
          (fun w hw j hj => heldEarly w hw j (by omega))
          (fun w hw j hj => enough w hw j (by omega))
          (fun w hw j hj => terminal w hw j (by omega))
          (fun w hw j ep hj => bounded w hw j ep (by omega))
          room
          (fun w hw j hj => roots w hw j (by omega))
          (fun a ha i hi => absent a ha i (by omega))
          covers
          (fun v hv j hd hj => parentCovers T low (by omega) v hv j hd hj)
          receiver atTime upToDate known stateOk tree route
          ⟨epoch, epochBegin, epochNext, beginTime, endTime, beginOk', nextOk, beginTimeOk,
            endTimeOk, fresh, atTime ▸ complete,
            votes.votesInSlots fits endTimeOk (by omega), lateUpgraded, majority⟩
          receiverHeadOk).resolve_right keys
        exact step)
  rcases result with cover | alternative
  · exact .inl cover
  · exact .inr alternative

/-- A guarded historical margin keeps the block on every honest head chain until the horizon.

Every up-to-date honest head from the call to the horizon descends from the block.

Otherwise two honest stores hold different blocks at one root, or direct-safety evidence exists.

A safety threshold subtracting the exit reserve would make the reserve and exits fixed bounds. -/
public theorem Execution.honestHeadsCover_of_historical_anchor [DecidablePred (· ∈ J)] {Δ : ℕ}
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The Byzantine threshold is at most 50 percent.
    (preGloas : fork < .glamsterdam) {time : ℕ}
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes (e := e) time)
    (dutyCtx : DutyCtx (e := e) Δ time) (windows : AssignmentWindowAgreement (e := e) time)
    {n : ℕ} {block : BeaconBlock preset fork}
    -- A voter activated at its vote's target two epochs after the parent is assumed in the window.
    (newVoters : NewlyActiveVotersInHeadWindow (e := e) block.parentRoot (e.world n).time time)
    {anchor : Store preset fork}
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that valid blocks keep, and the caller `u` is honest.
    (sound : Invariant anchorState) {u : ValidatorIndex} (caller : u ∈ J)
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, ((e.world n).state u).getHead config = .ok node ∧ node.root = head)
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : (e.world n).time = begin.toNat)
    (blockOk : ((e.world n).state u).block root = .ok block)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots config head source first
      last = .ok maximum)
    (parentParticipantsOk : ((e.world n).state u).getCommitteesBetweenSlots config head first
      beforeBlock = .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryIndexable)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The score of the pending node of `root` in the tally of `source` is `support`.
    (supportOk : ((e.world n).state u).scoreFromTally (((e.world n).state u).tallyVotes source)
      { root } = .ok support)
    (discountOk : ((e.world n).state u).computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : ((e.world n).state u).getAdversarialWeight config head source root =
      .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : (e.world n).time ≤ time)
    (sourceReads : SourceWindowReadsAbove (e := e) block.parentRoot parent n time source)
    (drift : WindowMarginDriftNear (e := e) block.parentRoot parent n time checkpoint source
      shift)
    {finish : Slot}
    -- The reserve is read up to the slot before the current slot of an honest reference store.
    --
    -- That store is at the horizon or later.
    (reserve : SourceWindowReserve (J := J) (config := config) ((e.world n).state u) head source
      first finish)
    {x : ValidatorIndex} (reference : x ∈ J) {m : ℕ} (referenceTime : time ≤ (e.world m).time)
    (referenceUpToDate : UpToDate config checks sources (e.world m).time ((e.world m).view x)
      ((e.world m).state x))
    {referenceSlot : Slot}
    (referenceSlotOk : ((e.world m).state x).getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    -- The stake ceiling is `2 * 10^8` ETH, above mainnet's active stake.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    -- Each receiver's proposer score follows from the stake ceiling and the proposer-score fit.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    (headDescends : ((e.world n).state u).isAncestor { root := head } { root } = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : ((e.world n).state u).isAncestor { root := block.parentRoot }
      { root := historical } = .ok true)
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (historyCovers : HonestHeadsCover (e := e) historical epochStartTime.toNat (e.world n).time)
    (absent : AnchorParentAbsent (e := e) time)
    -- The parent's coverage over the same interval is still assumed.
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1))
    -- The receivers' reads are derived.
    --
    -- The justified state comes from the head walk, and the windows come from this fit.
    --
    -- Mainnet and minimal satisfy this fit.
    (fit : config.CommitteeWindowsFit preset)
    -- The root's viability is assumed too.
    --
    -- It says that no honest justified checkpoint over the interval conflicts with the root.
    --
    -- That is the checkpoint-consistency half of the safety of the confirmation, not derived here.
    --
    -- A companion theorem derives its late half from an honest signer.
    (viable : RootViable (e := e) root (e.world n).time time)
    -- An assumption on the run: every near receiver reads the source checkpoint.
    --
    -- The viability gives no epoch bound, so the bound is the largest epoch.
    (reads : NearJustifiedReadsSource (e := e) block.parentRoot parent n time checkpoint
      (UInt64.ofNat (2 ^ 64 - 1)))
    -- The exits of each receiver within two epochs of the parent are assumed.
    (exits : ReceiverWindowExitsNear (e := e) (computeEpochAtSlot preset parent.slot) source first
      (e.world n).time time)
    -- The late duty majority is assumed.
    (late : LateDutyMajority (e := e) (computeEpochAtSlot preset parent.slot)
      (e.world n).time time) :
    HonestHeadsCover (e := e) root (e.world n).time (time + 1) ∨
      HonestCollision (e := e) time ∨
      -- That evidence is relative to the anchor, and its drift counts from the anchor.
      --
      -- With enough churn since the anchor, it holds with no accountable key.
      HistoricalDirectSafetyEvidence (e := e) pre time := by
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  -- The induction on time replaces the earlier coverage of the root that each step assumes.
  --
  -- Until two epochs after the parent's epoch, each step is the historical-anchor step.
  --
  -- After that, each step is the duty-epoch step, which needs a late duty majority at the receiver.
  --
  -- Both steps read finality only within one store, so no finality across stores is assumed.
  exact (Execution.honestHeadsCover_of_viableAt
    (room := fun gloas => absurd gloas (Nat.not_le_of_lt preGloas))
    (ringWindow := fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt preGloas))
    (windowsRead := fun gloas => absurd gloas (Nat.not_le_of_lt preGloas))
    (counts := fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt preGloas))
    (B := 0) (chargedMargin := by omega)
    (lossBound := fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt preGloas))
    minLookahead
    maxLookahead ring
    half votes dutyCtx windows
    (Execution.votersInHeadWindow_of_newlyActive anchored start (UInt64.le_of_eq anchorSlot)
      fit.positive minLookahead maxLookahead ring newVoters
      (fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt preGloas))
      (activeVoters_of_beforePq (Nat.lt_of_lt_of_le preGloas (by decide))))
    anchorCtx sound caller callerUpToDate headNode slotOk beginOk timeEq blockOk parentOk sourceOk
    boostOk
    firstOk lastOk beforeOk maximumOk parentParticipantsOk registry aligned increment supportOk
    discountOk adversaryOk callerTime sourceReads drift reserve reference referenceTime
    referenceUpToDate referenceSlotOk finishOk bounded roots unslashed ceiling scoreFits
    parameters genesis pre (pre.registrationsPossessed_of_uncrossed
      (.of_lt_izar (Nat.lt_trans preGloas (by decide)))) heldEarly enough terminal headDescends
      historicalBelow callerEpochOk
    historicalEpochOk near epochStartOk epochStartTimeOk historyCovers absent parentCovers fit
    -- The assumed viability gives no epoch, so the largest epoch is the bound.
    (bound := UInt64.ofNat (2 ^ 64 - 1))
    (fun _ low high _ w receiver k nodes _ atTime upToDate _ tree =>
      (viable w receiver k nodes (atTime ▸ low) (atTime ▸ high) upToDate tree).imp_right
        fun inTree => ⟨inTree, epoch_le_max _⟩)
    reads exits late
    ).resolve_right (NoLegacyKeyCollision.of_lt_pq pre (Nat.lt_trans preGloas (by decide)))

/-- A guarded historical margin keeps the block on every honest head chain until the horizon.

It is the historical-anchor headline with the root's viability replaced by three narrower premises.

The other premises and the conclusion are those of the historical-anchor headline. -/
public theorem Execution.honestHeadsCover_of_signed_justification [DecidablePred (· ∈ J)] {Δ : ℕ}
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The Byzantine threshold is at most 50 percent.
    (preGloas : fork < .glamsterdam) {time : ℕ}
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes (e := e) time)
    (dutyCtx : DutyCtx (e := e) Δ time) (windows : AssignmentWindowAgreement (e := e) time)
    {n : ℕ} {block : BeaconBlock preset fork}
    -- A voter activated at its vote's target two epochs after the parent is assumed in the window.
    (newVoters : NewlyActiveVotersInHeadWindow (e := e) block.parentRoot (e.world n).time time)
    {anchor : Store preset fork}
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that valid blocks keep, and the caller `u` is honest.
    (sound : Invariant anchorState) {u : ValidatorIndex} (caller : u ∈ J)
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, ((e.world n).state u).getHead config = .ok node ∧ node.root = head)
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : (e.world n).time = begin.toNat)
    (blockOk : ((e.world n).state u).block root = .ok block)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots config head source first
      last = .ok maximum)
    (parentParticipantsOk : ((e.world n).state u).getCommitteesBetweenSlots config head first
      beforeBlock = .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryIndexable)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The score of the pending node of `root` in the tally of `source` is `support`.
    (supportOk : ((e.world n).state u).scoreFromTally (((e.world n).state u).tallyVotes source)
      { root } = .ok support)
    (discountOk : ((e.world n).state u).computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : ((e.world n).state u).getAdversarialWeight config head source root =
      .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : (e.world n).time ≤ time)
    (sourceReads : SourceWindowReadsAbove (e := e) block.parentRoot parent n time source)
    (drift : WindowMarginDriftNear (e := e) block.parentRoot parent n time checkpoint source
      shift)
    {finish : Slot}
    (reserve : SourceWindowReserve (J := J) (config := config) ((e.world n).state u) head source
      first finish)
    {x : ValidatorIndex} (reference : x ∈ J) {m : ℕ} (referenceTime : time ≤ (e.world m).time)
    (referenceUpToDate : UpToDate config checks sources (e.world m).time ((e.world m).view x)
      ((e.world m).state x))
    {referenceSlot : Slot}
    (referenceSlotOk : ((e.world m).state x).getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    (headDescends : ((e.world n).state u).isAncestor { root := head } { root } = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : ((e.world n).state u).isAncestor { root := block.parentRoot }
      { root := historical } = .ok true)
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (historyCovers : HonestHeadsCover (e := e) historical epochStartTime.toNat (e.world n).time)
    (absent : AnchorParentAbsent (e := e) time)
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    -- Justified checkpoints of the call's epoch or before are comparable with the root.
    (consistent : EarlyJustifiedConsistent (e := e) root callerEpoch (e.world n).time time)
    -- The root keeps a viable leaf when it strictly descends from the justified block.
    (leaf : RootKeepsViableLeaf (e := e) root (e.world n).time time)
    -- Each later justified checkpoint has an honest signer.
    (signed : JustifiedHonestlySigned (e := e) callerEpoch (e.world n).time time)
    -- An assumption here: near receivers justified by the caller's epoch read the source.
    (reads : NearJustifiedReadsSource (e := e) block.parentRoot parent n time checkpoint
      callerEpoch)
    (exits : ReceiverWindowExitsNear (e := e) (computeEpochAtSlot preset parent.slot) source first
      (e.world n).time time)
    (late : LateDutyMajority (e := e) (computeEpochAtSlot preset parent.slot)
      (e.world n).time time) :
    HonestHeadsCover (e := e) root (e.world n).time (time + 1) ∨
      HonestCollision (e := e) time ∨
      -- That evidence is relative to the anchor, and its drift counts from the anchor.
      --
      -- With enough churn since the anchor, it holds with no accountable key.
      HistoricalDirectSafetyEvidence (e := e) pre time := by
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  have positive := fit.positive
  classical
  -- Two honest stores up to the horizon collide, or no step below meets a collision.
  by_cases collide : HonestCollision (e := e) time
  · exact .inr (.inl collide)
  have callerHeld : ((e.world n).state u).blocks[root]? = some block :=
    Store.block_ok_iff.mp blockOk
  have forward := e.forwardReachable
    (fun a ha => (start a ha) ▸ Store.ForwardReachable.anchor anchored)
  -- The block is at or before the call slot, and the call slot is in the caller's epoch.
  have blockLe : block.slot ≤ slot := by
    obtain ⟨current, currentOk, blocks, _⟩ :=
      (forward n u caller).slots_le_current slots (UInt64.le_of_eq anchorSlot)
    rw [slotOk, Except.ok.injEq] at currentOk
    subst current
    exact blocks root block callerHeld
  have callEpochEq : computeEpochAtSlot preset slot = callerEpoch := by
    have read := callerEpochOk
    simp only [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at read
    exact read
  exact (Execution.honestHeadsCover_of_viableAt
    (room := fun gloas => absurd gloas (Nat.not_le_of_lt preGloas))
    (ringWindow := fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt preGloas))
    (windowsRead := fun gloas => absurd gloas (Nat.not_le_of_lt preGloas))
    (counts := fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt preGloas))
    (B := 0) (chargedMargin := by omega)
    (lossBound := fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt preGloas))
    minLookahead maxLookahead ring
    half votes dutyCtx windows
    (Execution.votersInHeadWindow_of_newlyActive anchored start (UInt64.le_of_eq anchorSlot)
      positive minLookahead maxLookahead ring newVoters
      (fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt preGloas))
      (activeVoters_of_beforePq (Nat.lt_of_lt_of_le preGloas (by decide))))
    anchorCtx sound caller callerUpToDate headNode slotOk beginOk timeEq blockOk parentOk sourceOk
    boostOk
    firstOk lastOk beforeOk maximumOk parentParticipantsOk registry aligned increment supportOk
    discountOk adversaryOk callerTime sourceReads drift reserve reference referenceTime
    referenceUpToDate referenceSlotOk finishOk bounded roots unslashed ceiling scoreFits
    parameters genesis pre (pre.registrationsPossessed_of_uncrossed
      (.of_lt_izar (Nat.lt_trans preGloas (by decide)))) heldEarly enough terminal headDescends
      historicalBelow callerEpochOk
    historicalEpochOk near epochStartOk epochStartTimeOk historyCovers absent parentCovers fit
    (fun T low high covers w receiver k nodes hd atTime upToDate headOk tree => by
      have lowK : (e.world n).time ≤ (e.world k).time := atTime ▸ low
      have highK : (e.world k).time ≤ time := atTime ▸ high
      by_cases later : callerEpoch < ((e.world k).state w).justifiedCheckpoint.epoch
      · -- A later justified checkpoint descends from the root, through its honest signer.
        --
        -- That validator signed its vote after the call, from a head that the induction covers.
        obtain ⟨current, currentOk, _, _⟩ :=
          (forward k w receiver).slots_le_current slots (UInt64.le_of_eq anchorSlot)
        exact .inl ((justified_descends_of_signer anchorCtx
          positive fits roots caller callerHeld callerTime beginOk timeEq blockLe
          callEpochEq covers high receiver atTime upToDate headOk currentOk later
          (signed w receiver k current lowK highK upToDate currentOk later)).resolve_right collide)
      · -- An early justified checkpoint: the assumed consistency and the kept leaf.
        exact (route_of_split
          (consistent w receiver k lowK highK upToDate (UInt64.not_lt.mp later))
          (leaf w receiver k nodes lowK highK upToDate tree)).imp_right
          fun inTree => ⟨inTree, UInt64.not_lt.mp later⟩)
    reads exits late
    ).resolve_right (NoLegacyKeyCollision.of_lt_pq pre (Nat.lt_trans preGloas (by decide)))

/-- A guarded historical margin keeps the block on every honest head chain until the horizon.

It is the signed-justification headline with its honest signer derived.

So the late half of the root's viability needs no honest signer as a premise.

It rests on the Byzantine bound, the stake floors, the inclusion delay and anchor conditions. -/
public theorem Execution.honestHeadsCover_of_byzantine_bound [DecidablePred (· ∈ J)] {Δ : ℕ}
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The Byzantine threshold is at most 50 percent.
    (preGloas : fork < .glamsterdam) {time : ℕ}
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes (e := e) time)
    (dutyCtx : DutyCtx (e := e) Δ time) (windows : AssignmentWindowAgreement (e := e) time)
    {n : ℕ} {block : BeaconBlock preset fork}
    (newVoters : NewlyActiveVotersInHeadWindow (e := e) block.parentRoot (e.world n).time time)
    {anchor : Store preset fork}
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that valid blocks keep, and the caller `u` is honest.
    (sound : Invariant anchorState) {u : ValidatorIndex} (caller : u ∈ J)
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (headNode : ∃ node, ((e.world n).state u).getHead config = .ok node ∧ node.root = head)
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : (e.world n).time = begin.toNat)
    (blockOk : ((e.world n).state u).block root = .ok block)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots config head source first
      last = .ok maximum)
    (parentParticipantsOk : ((e.world n).state u).getCommitteesBetweenSlots config head first
      beforeBlock = .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryIndexable)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The score of the pending node of `root` in the tally of `source` is `support`.
    (supportOk : ((e.world n).state u).scoreFromTally (((e.world n).state u).tallyVotes source)
      { root } = .ok support)
    (discountOk : ((e.world n).state u).computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : ((e.world n).state u).getAdversarialWeight config head source root =
      .ok adversary)
    (margin : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    (callerTime : (e.world n).time ≤ time)
    (sourceReads : SourceWindowReadsAbove (e := e) block.parentRoot parent n time source)
    (drift : WindowMarginDriftNear (e := e) block.parentRoot parent n time checkpoint source
      shift)
    {finish : Slot}
    (reserve : SourceWindowReserve (J := J) (config := config) ((e.world n).state u) head source
      first finish)
    {x : ValidatorIndex} (reference : x ∈ J) {m : ℕ} (referenceTime : time ≤ (e.world m).time)
    (referenceUpToDate : UpToDate config checks sources (e.world m).time ((e.world m).view x)
      ((e.world m).state x))
    {referenceSlot : Slot}
    (referenceSlotOk : ((e.world m).state x).getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    -- From PQ the preset has the ring window (`RingWindow.mainnet`, `RingWindow.minimal`).
    (ringWindow : .pq ≤ fork → RingWindow preset)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    (headDescends : ((e.world n).state u).isAncestor { root := head } { root } = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : ((e.world n).state u).isAncestor { root := block.parentRoot }
      { root := historical } = .ok true)
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (historyCovers : HonestHeadsCover (e := e) historical epochStartTime.toNat (e.world n).time)
    (absent : AnchorParentAbsent (e := e) time)
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    (consistent : EarlyJustifiedConsistent (e := e) root callerEpoch (e.world n).time time)
    (leaf : RootKeepsViableLeaf (e := e) root (e.world n).time time)
    -- The anchor's latest header must be the anchor block's, with a zero state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    -- The signer follows from Byzantine stake below two thirds in each state counting later votes.
    (byzantine : ByzantineCountedStake (e := e) callerEpoch (e.world n).time time)
    -- An assumption here: near receivers justified by the caller's epoch read the source.
    (reads : NearJustifiedReadsSource (e := e) block.parentRoot parent n time checkpoint
      callerEpoch)
    (exits : ReceiverWindowExitsNear (e := e) (computeEpochAtSlot preset parent.slot) source first
      (e.world n).time time)
    (late : LateDutyMajority (e := e) (computeEpochAtSlot preset parent.slot)
      (e.world n).time time) :
    HonestHeadsCover (e := e) root (e.world n).time (time + 1) ∨
      HonestCollision (e := e) time ∨
      HistoricalDirectSafetyEvidence (e := e) pre time := by
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  -- The anchor state is held at the caller, so the caller's epoch is not before the anchor's.
  have reached := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  obtain ⟨anchorRoot, -, anchorHeld⟩ := reached.reachable.anchor_known
  obtain ⟨anchorKept, stateHeld, isAnchor, -⟩ :=
    reached.reachable.blockStatesFromParents anchorHeld
  rw [isAnchor rfl] at stateHeld
  have afterAnchor := reached.forwardReachable.blockState_epoch_le_current slots
    (UInt64.le_of_eq anchorSlot) callerEpochOk anchorRoot anchorState stateHeld
  exact Execution.honestHeadsCover_of_signed_justification
    minLookahead maxLookahead ring preGloas half votes dutyCtx
    windows newVoters anchorCtx sound caller callerUpToDate headNode
    slotOk beginOk timeEq blockOk parentOk sourceOk boostOk firstOk lastOk beforeOk maximumOk
    parentParticipantsOk registry aligned increment supportOk discountOk adversaryOk margin
    callerTime sourceReads drift reserve reference referenceTime referenceUpToDate
    referenceSlotOk finishOk bounded roots unslashed ceiling scoreFits parameters
    genesis pre heldEarly enough terminal headDescends historicalBelow callerEpochOk
    historicalEpochOk near epochStartOk epochStartTimeOk historyCovers absent parentCovers fit
    consistent leaf
    ((Execution.justifiedHonestlySigned anchored start anchorSlot anchorHeader anchorZero slots
        parameters ringWindow delay genesis pre (pre.registrationsPossessed_of_uncrossed
      (.of_lt_izar (Nat.lt_trans preGloas (by decide))))
        roots absent heldEarly bounded enough terminal afterAnchor
        byzantine
        ).resolve_right (NoLegacyKeyCollision.of_lt_pq pre (Nat.lt_trans preGloas (by decide))))
    reads exits late

/-- The root of a checked call is viable at each time from the call, or an alternative holds. -/
private theorem viableAt_or_alternative_of_checked_call [DecidablePred (· ∈ J)] {Δ : ℕ}
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of RANDAO mixes holds more than the minimum seed lookahead plus three epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The bound on the times that the assumptions read.
    {time : ℕ}
    -- Honest duties due by `time` give votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) time)
    -- Synchrony `Δ`, timely votes, positive slots, and block and prompt assumptions up to `time`.
    (dutyCtx : DutyCtx (e := e) Δ time)
    -- Up to `time`, honest duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) time)
    -- The parameters let every committee window read from a held head state.
    (fit : config.CommitteeWindowsFit preset)
    -- The anchor's store.
    {anchor : Store preset fork}
    -- Honest stores start at the anchor, whose block is at the state's slot, the first of an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- The caller's store is up to date at event `n`.
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    -- The root, the source state, the slots, the block and its parent, the boost and the maximum.
    {root : Root} {source : BeaconState preset fork}
    {slot first last : Slot} {block parent : BeaconBlock preset fork} {boost maximum : Gwei}
    -- The caller's store reads its current slot `slot`.
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) {begin : UInt64}
    -- That slot starts at `begin`.
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    -- Event `n` is at the start of that slot.
    (timeEq : (e.world n).time = begin.toNat)
    -- The caller's store holds `block` at `root`.
    (blockOk : ((e.world n).state u).block root = .ok block)
    -- It holds the parent of the block too, as `parent`.
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    -- The slot after the parent is `first`, without overflow.
    (firstOk : addChecked parent.slot 1 = .ok first)
    -- The slot before the current slot is `last`, without underflow.
    (lastOk : subChecked slot 1 = .ok last)
    -- The caller's head.
    {head : ForkChoiceNode}
    -- The committees of the slots from `first` to `last`, both included, weigh `maximum`.
    (maximumOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots config head.root source
      first last = .ok maximum)
    -- Each position of the source registry fits a 64-bit validator index.
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryIndexable)
    -- Each effective balance of the source is a whole number of increments.
    (aligned : EffectiveBalancesAligned source)
    -- An increment is a whole number of 100 Gwei.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The votes counted in the source give `root` the support `support`.
    (supportOk : ((e.world n).state u).scoreFromTally (((e.world n).state u).tallyVotes source)
      { root } = .ok support)
    -- The discount of `root` for the empty slots before it is `discount`.
    (discountOk : ((e.world n).state u).computeEmptySlotSupportDiscount config head.root source
      root = .ok discount)
    -- The largest weight that the adversary can give `root` is `adversary`.
    (adversaryOk : ((e.world n).state u).getAdversarialWeight config head.root source root =
      .ok adversary)
    -- The maximum, boost, twice the adversary and `shift` sum below discount plus twice support.
    (marginLt : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat)
    -- The time of event `n` is at most `time`.
    (callerTime : (e.world n).time ≤ time)
    -- The last slot of the reserve windows.
    {finish : Slot}
    -- Each window of the head from `first` to `finish` has little Byzantine stake at the source.
    (reserve : SourceWindowReserve (J := J) (config := config) ((e.world n).state u) head.root
      source first finish)
    -- The reference validator `x` is honest.
    {x : ValidatorIndex} (reference : x ∈ J) {m : ℕ}
    -- Event `m` is at or after `time`.
    (referenceTime : time ≤ (e.world m).time)
    -- The reference store is up to date at event `m`.
    (referenceUpToDate : UpToDate config checks sources (e.world m).time ((e.world m).view x)
      ((e.world m).state x))
    -- The current slot of the reference store.
    {referenceSlot : Slot}
    -- The reference store reads its current slot `referenceSlot`.
    (referenceSlotOk : ((e.world m).state x).getCurrentSlot config = .ok referenceSlot)
    -- The slot before it is `finish`, without underflow.
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    -- The horizon of the approved epochs.
    {horizon : Epoch}
    -- Up to `time`, honest stores have current epochs within the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    -- Up to `time`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Up to `time`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    -- From PQ the preset has the ring window (`RingWindow.mainnet`, `RingWindow.minimal`).
    (ringWindow : .pq ≤ fork → RingWindow preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run reaches the anchor state from `g`.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    -- No two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    (keys : NoLegacyKeyCollision pre)
    -- Up to `time`, each held honest state is before the next configured fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    -- Up to `time`, each run to a held state meets the stake floor of direct safety at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    -- Up to `time`, eligible held terminal states have over three halves of an increment in stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    -- The caller's head descends from `root`.
    (headDescends : ((e.world n).state u).isAncestor { root := head.root } { root } =
      .ok true)
    -- A historical root, and the epochs of the caller and of that root.
    {historical : Root} {callerEpoch historicalEpoch : Epoch}
    -- The parent of the block descends from `historical`.
    (historicalBelow : ((e.world n).state u).isAncestor { root := block.parentRoot }
      { root := historical } = .ok true)
    -- The caller's store reads its current epoch `callerEpoch`.
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    -- The historical block is of the epoch `historicalEpoch`.
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    -- The caller's epoch is at most one epoch after the historical one.
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    -- Up to `time`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) time)
    -- The anchor's justified epoch, and the margin of the pinning.
    {anchorEpoch : Epoch} {margin : ℕ}
    -- The anchor's justified epoch is `anchorEpoch`.
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- Up to `time`, an honest voter set of this call pins the justified checkpoints of its epoch.
    (pinned : JustifiedPinnedAt (e := e) anchorEpoch margin 0 time u n)
    -- The latest header of the anchor state is that of the anchor block, save its state root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of that header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- Up to `time`, Byzantine stake is below two thirds in counting states after `anchorEpoch`.
    (byzantine : ByzantineCountedStake (e := e) anchorEpoch 0 time)
    -- A target with an honest quorum at a call is included by the start of the epoch after next.
    (included : TargetIncluded (e := e) time)
    -- Up to `time`, a call's honest voter set keeps its stake in counting states, within a reserve.
    (quorumDrift : QuorumDriftWithin (e := e) horizon time)
    -- The anchor state's genesis time, in milliseconds, is `genesisTimeMs`.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- An increment is positive.
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The store of the rule, the start of its walk, and the roots before and after `root`.
    {fcr : FastConfirmationStore} {startRoot : Root} {chain later : List Root}
    -- The caller's head is `head`.
    (headOk : ((e.world n).state u).getHead config = .ok head)
    -- The call at event `n` that confirmed `root` from `startRoot` has its checkpoint inputs.
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr
      head startRoot root)
    -- The roots from just after `startRoot` to the head are `chain`, then `root`, then `later`.
    (walked : ((e.world n).state u).getAncestorRoots head.root startRoot =
      .ok (chain ++ root :: later))
    -- Each walked root through `root` has a stored post-state justified at most one epoch before.
    (realized : AcceptedRealizedRecent ((e.world n).state u) (chain ++ [root]))
    -- Each of those roots of an earlier epoch is realized as justified by the head's state.
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) config head.root (chain ++ [root]))
    -- Each up-to-date honest head from the call through `time` descends from `startRoot`.
    (startCovers : HonestHeadsCover (e := e) startRoot (e.world n).time (time + 1))
    -- Up to `time`, each honest checkpoint state has active stake at most `2 * 10^17` Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    -- The proposer score fits 64 bits for active stakes up to `2 * 10^17` Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- From Gloas, the anchor's registry leaves room for the deposits of each epoch to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas, the head reads fit 64 bits for active stakes up to `2 * 10^17` Gwei.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, up to `time`, honest justified states cap weak-head weights at `2 * 10^17` Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) time)
    -- From PQ the preset's seed lookahead keeps attesting sets well formed.
    (lookahead : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ each caller's window of an epoch reads and covers its active validators:
    --
    -- an open premise (PQ-FORK).
    (callerWindows : CallerEpochWindowsRead (e := e) time) :
    -- For each `T` from the call to `time`, coverage before `T` makes `root` viable at `T`.
    ((∀ T, (e.world n).time ≤ T → T ≤ time →
      HonestHeadsCover (e := e) root (e.world n).time T →
        -- Each has `root` below its justified block, or in its tree, justified by the call's epoch.
        RootViableAt (e := e) root T (computeEpochAtSlot preset slot)) ∧
      -- Every up-to-date honest store from the call to `time` has a head.
      HonestHeadsExist (e := e) (e.world n).time time) ∨
      -- Or two honest stores hold different blocks at one root, by `time`.
      HonestCollision (e := e) time ∨
      -- Or an honest store has two runs from the anchor that give direct-safety evidence.
      HistoricalDirectSafetyEvidence (e := e) pre time ∨
      -- Or two honest stores hold different justified checkpoints, realized or not, of one epoch.
      CrossStoreJustifiedEvidence (e := e) pre time ∨
        -- Or an honest finality conflicts with a held state's justification, with evidence.
        HeldStateFinalityEvidence (e := e) pre time := by
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  -- Honest validators sign each justified checkpoint after the anchor's epoch.
  have afterAnchor : getCurrentEpoch anchorState ≤ anchorEpoch := by
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
    rw [← anchorEpochOk, anchorRun.justifiedCheckpointOk]
    exact UInt64.le_refl _
  have signedAll := (Execution.justifiedHonestlySigned anchored start anchorSlot anchorHeader
    anchorZero slots parameters ringWindow delay genesis pre possessed roots absent heldEarly
    bounded enough terminal
    afterAnchor byzantine).resolve_right keys
  -- Every honest store has a head, unless stores collide or historical evidence holds.
  have signed : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 time :=
    anchorEpochOk ▸ signedAll
  rcases (e.honestHeadsExist_or_evidence_of_gated dutyCtx votes
      anchorCtx signed roots absent bounded parameters genesis pre
      possessed heldEarly enough terminal ceiling scoreFits fit.seeds room weights supply lookahead
      ringWindow (fun _ => fit) (e.world n).time).resolve_right keys with
    exist | collision | evidence
  rotate_left
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inl evidence))
  -- The root's realized justification is at most two epochs before the call's epoch.
  have known := Store.block_ok_iff.mp blockOk
  obtain ⟨rootBlock, rootState, rootKnown, rootStored, rootRecent⟩ := realized root (by simp)
  rw [known, Option.some.injEq] at rootKnown
  subst rootKnown
  obtain ⟨epoch, -, rootEpoch, startEpoch, epochOk, -, rootEpochOk, startEpochOk, startRecent, -⟩ :=
    inputs.1
  have epochEq : computeEpochAtSlot preset slot = epoch := by
    simpa [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure] using epochOk
  subst epochEq
  obtain ⟨rootAgain, startBlock, rootAgainOk, startBlockOk, startLt⟩ :=
    Store.slot_lt_of_mem_getAncestorRoots (member := root) walked (by simp) (by simp)
  rw [blockOk, Except.ok.injEq] at rootAgainOk
  subst rootAgainOk
  simp only [Store.getBlockEpoch, blockOk, startBlockOk, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at rootEpochOk startEpochOk
  subst rootEpochOk
  subst startEpochOk
  have startRootLe := epoch_le_of_slot_le (preset := preset) startBlock.slot block.slot
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp startLt))
  have recency : (computeEpochAtSlot preset slot).toNat ≤
      rootState.currentJustifiedCheckpoint.epoch.toNat + 2 := by omega
  -- The root is held from the call on, from the honest vote behind the margin.
  have vote := e.honest_vote_of_caller_margin slots minLookahead maxLookahead ring
    anchored anchorSlot start caller slotOk blockOk parentOk firstOk lastOk
    maximumOk registry aligned increment supportOk discountOk adversaryOk marginLt callerTime
    reserve reference
    referenceTime referenceUpToDate referenceSlotOk finishOk headDescends historicalBelow
    callerEpochOk historicalEpochOk near absent ringWindow
  rcases (e.rootHeld_of_honest_vote pre possessed sync slots fits admitted prompt
      anchored sound anchorSlot anchorBoundary start bounded roots absent parameters genesis
      heldEarly enough terminal caller beginOk timeEq callerTime known rootStored recency vote
      ).resolve_right keys with
    holds | collision | heldEvidence
  rotate_left
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inr (.inr heldEvidence)))
  -- The root's step at each time, split once on a collision and on each evidence.
  by_cases collide : HonestCollision (e := e) time
  · exact .inr (.inl collide)
  by_cases historical : HistoricalDirectSafetyEvidence (e := e) pre time
  · exact .inr (.inr (.inl historical))
  by_cases crossJustified : CrossStoreJustifiedEvidence (e := e) pre time
  · exact .inr (.inr (.inr (.inl crossJustified)))
  by_cases heldEvidence : HeldStateFinalityEvidence (e := e) pre time
  · exact .inr (.inr (.inr (.inr heldEvidence)))
  refine .inl ⟨fun T low high covers => ?_, exist⟩
  exact ((e.rootViableAt_of_checked_or_evidence pre possessed dutyCtx
      votes
      windows fit ringWindow callerWindows ring incrementPositive anchorCtx anchorEpochOk
      bounded roots absent pinned signedAll quorumDrift unslashed terminal anchorGenesis
      parameters genesis heldEarly enough included ceiling scoreFits weights supply caller
      callerUpToDate slotOk beginOk timeEq headOk inputs walked realized realizedHead startCovers
      holds T low high covers room lookahead).resolve_right keys).resolve_right
    (not_or.mpr ⟨collide, not_or.mpr ⟨historical, not_or.mpr ⟨heldEvidence, crossJustified⟩⟩⟩)

/-- Every up-to-date honest head descends from a checked call's confirmed root, up to `time`.

Otherwise two honest stores collide, or historical, cross-store or held-state evidence holds.

The checks of the call replace the consistency and the leaf premises.

Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.

That would be a collision of SHAKE256. -/
public theorem Execution.honestHeadsCover_of_checked_call [DecidablePred (· ∈ J)] {Δ : ℕ}
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ}
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes (e := e) time)
    (dutyCtx : DutyCtx (e := e) Δ time) (windows : AssignmentWindowAgreement (e := e) time)
    {n : ℕ} {block : BeaconBlock preset fork}
    (newVoters : NewlyActiveVotersInHeadWindow (e := e) block.parentRoot (e.world n).time time)
    {anchor : Store preset fork}
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that valid blocks keep, and the caller `u` is honest.
    (sound : Invariant anchorState) {u : ValidatorIndex} (caller : u ∈ J)
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : (e.world n).time = begin.toNat)
    (blockOk : ((e.world n).state u).block root = .ok block)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots config head source first
      last = .ok maximum)
    (parentParticipantsOk : ((e.world n).state u).getCommitteesBetweenSlots config head first
      beforeBlock = .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryIndexable)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The score of the pending node of `root` in the tally of `source` is `support`.
    (supportOk : ((e.world n).state u).scoreFromTally (((e.world n).state u).tallyVotes source)
      { root } = .ok support)
    (discountOk : ((e.world n).state u).computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : ((e.world n).state u).getAdversarialWeight config head source root =
      .ok adversary)
    -- The margin pays twice the receivers' voter loss bound `B` on top of the drift's `shift`.
    {B : ℕ}
    (chargedMarginLt : maximum.toNat + boost.toNat + 2 * adversary.toNat + (shift + 2 * B) <
      discount.toNat + 2 * support.toNat)
    (callerTime : (e.world n).time ≤ time)
    (sourceReads : SourceWindowReadsAbove (e := e) block.parentRoot parent n time source)
    (drift : WindowMarginDriftNear (e := e) block.parentRoot parent n time checkpoint source
      shift)
    {finish : Slot}
    (reserve : SourceWindowReserve (J := J) (config := config) ((e.world n).state u) head source
      first finish)
    {x : ValidatorIndex} (reference : x ∈ J) {m : ℕ} (referenceTime : time ≤ (e.world m).time)
    (referenceUpToDate : UpToDate config checks sources (e.world m).time ((e.world m).view x)
      ((e.world m).state x))
    {referenceSlot : Slot}
    (referenceSlotOk : ((e.world m).state x).getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    -- From PQ the preset has the ring window (`RingWindow.mainnet`, `RingWindow.minimal`).
    (ringWindow : .pq ≤ fork → RingWindow preset)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    (headDescends : ((e.world n).state u).isAncestor { root := head } { root } = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : ((e.world n).state u).isAncestor { root := block.parentRoot }
      { root := historical } = .ok true)
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (historyCovers : HonestHeadsCover (e := e) historical epochStartTime.toNat (e.world n).time)
    (absent : AnchorParentAbsent (e := e) time)
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    {anchorEpoch : Epoch} {margin : ℕ}
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (pinned : JustifiedPinnedAt (e := e) anchorEpoch margin 0 time u n)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    (byzantine : ByzantineCountedStake (e := e) anchorEpoch 0 time)
    (included : TargetIncluded (e := e) time)
    (quorumDrift : QuorumDriftWithin (e := e) horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    {fcr : FastConfirmationStore} {headOfCall : ForkChoiceNode} {startRoot : Root}
    {chain later : List Root}
    (headOk : ((e.world n).state u).getHead config = .ok headOfCall)
    (headEq : headOfCall.root = head)
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr
      headOfCall startRoot root)
    (walked : ((e.world n).state u).getAncestorRoots head startRoot = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent ((e.world n).state u) (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) config head (chain ++ [root]))
    (startCovers : HonestHeadsCover (e := e) startRoot (e.world n).time (time + 1))
    -- An assumption here: near receivers justified by the call's epoch read the source checkpoint.
    --
    -- The confirmation step derives it for each walked member.
    (reads : NearJustifiedReadsSource (e := e) block.parentRoot parent n time checkpoint
      (computeEpochAtSlot preset slot))
    (exits : ReceiverWindowExitsNear (e := e) (computeEpochAtSlot preset parent.slot) source first
      (e.world n).time time)
    (late : LateDutyMajority (e := e) (computeEpochAtSlot preset parent.slot)
      (e.world n).time time)
    -- From Gloas, the anchor's registry must leave room up to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas, the head-weight bundle must fit.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, each honest justified state must bound weak-head weights by `2 * 10^17` Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) time)
    -- From PQ the preset's seed lookahead keeps attesting sets well formed.
    (lookahead : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ each caller's window of an epoch reads and covers its active validators:
    --
    -- an open premise (PQ-FORK).
    (callerWindows : CallerEpochWindowsRead (e := e) time)
    -- From PQ the near receivers' committee windows read, an open assumption on the run.
    (windowsRead : .glamsterdam ≤ fork →
      ReceiverCommitteeWindowsRead (e := e) block.parentRoot parent n time)
    -- From PQ voters active before a far target are in the head's window, an open assumption.
    (activeVoters : ActiveVotersInHeadWindow (e := e) block.parentRoot (e.world n).time time)
    -- From PQ SourceWindowMargin's reads of the near windows' counts.
    (counts : .pq ≤ fork →
      NearWindowCounts (e := e) block.parentRoot parent u n head time)
    -- From PQ the receivers lose at most `B` of the caller's voters of the source.
    (lossBound : .pq ≤ fork → VoterLossWithin (e := e) block.parentRoot parent u n source B time) :
    (HonestHeadsCover (e := e) root (e.world n).time (time + 1) ∨
      HonestCollision (e := e) time ∨
      HistoricalDirectSafetyEvidence (e := e) pre time ∨
      CrossStoreJustifiedEvidence (e := e) pre time ∨
        HeldStateFinalityEvidence (e := e) pre time) ∨
    -- Or two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr collision
  have keys : NoLegacyKeyCollision pre := collision
  refine .inl ?_
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  have marginLt : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat := by omega
  subst headEq
  rcases viableAt_or_alternative_of_checked_call (ringWindow := ringWindow) (room := room)
      (weights := weights)
      (lookahead := lookahead)
      (callerWindows := callerWindows) (supply := supply) minLookahead maxLookahead ring votes
      dutyCtx windows fit anchorCtx sound
      caller callerUpToDate slotOk beginOk timeEq blockOk parentOk firstOk lastOk maximumOk
      registry aligned increment supportOk discountOk adversaryOk marginLt callerTime reserve
      reference referenceTime referenceUpToDate referenceSlotOk finishOk bounded roots unslashed
      parameters genesis pre possessed keys heldEarly enough terminal headDescends historicalBelow
      callerEpochOk
      historicalEpochOk near absent anchorEpochOk pinned anchorHeader anchorZero delay byzantine
      included quorumDrift anchorGenesis incrementPositive headOk inputs walked realized
      realizedHead startCovers ceiling scoreFits with
    viable | alternatives
  swap
  · exact .inr alternatives
  rcases (Execution.honestHeadsCover_of_viableAt
    (room := room) (ringWindow := ringWindow)
    (windowsRead := windowsRead) (counts := counts) (lossBound :=
    lossBound)
    minLookahead
      maxLookahead ring
      half votes dutyCtx windows
      (Execution.votersInHeadWindow_of_newlyActive anchored start (UInt64.le_of_eq anchorSlot)
        fit.positive minLookahead maxLookahead ring newVoters ringWindow activeVoters)
      anchorCtx sound caller callerUpToDate ⟨_, headOk, rfl⟩ slotOk
      beginOk timeEq blockOk parentOk sourceOk boostOk firstOk lastOk beforeOk maximumOk
      parentParticipantsOk registry aligned increment supportOk discountOk adversaryOk
        chargedMarginLt
      callerTime sourceReads drift reserve reference referenceTime referenceUpToDate
      referenceSlotOk finishOk bounded roots unslashed ceiling scoreFits parameters genesis pre
      possessed
      heldEarly enough terminal headDescends historicalBelow callerEpochOk historicalEpochOk near
      epochStartOk epochStartTimeOk historyCovers absent parentCovers fit viable.1 reads exits
      late).resolve_right keys with
    cover | collision | historicalEvidence
  · exact .inl cover
  · exact .inr (.inl collision)
  · exact .inr (.inr (.inl historicalEvidence))

/-- A checked call's confirmed root is viable at each time from the call up to `time`.

Otherwise two honest stores collide, or historical, cross-store or held-state evidence holds.

The checks of the call replace the consistency and the leaf premises.

Otherwise two keys of the run to the anchor derive one legacy key at the PQ upgrade.

That would be a collision of SHAKE256. -/
public theorem Execution.rootViable_of_checked_call [DecidablePred (· ∈ J)] {Δ : ℕ}
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {time : ℕ}
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (votes : ValidatedDutyVotes (e := e) time)
    (dutyCtx : DutyCtx (e := e) Δ time) (windows : AssignmentWindowAgreement (e := e) time)
    {n : ℕ} {block : BeaconBlock preset fork}
    (newVoters : NewlyActiveVotersInHeadWindow (e := e) block.parentRoot (e.world n).time time)
    {anchor : Store preset fork}
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state has the properties that valid blocks keep, and the caller `u` is honest.
    (sound : Invariant anchorState) {u : ValidatorIndex} (caller : u ∈ J)
    (callerUpToDate : UpToDate config checks sources (e.world n).time ((e.world n).view u)
      ((e.world n).state u))
    {head root : Root} {source : BeaconState preset fork}
    {slot first last beforeBlock : Slot} {parent : BeaconBlock preset fork}
    {parentParticipants : Std.TreeSet ValidatorIndex} {boost maximum : Gwei}
    (slotOk : ((e.world n).state u).getCurrentSlot config = .ok slot) {begin : UInt64}
    (beginOk : computeTimeAtSlotMs config genesisTimeMs slot = .ok begin)
    (timeEq : (e.world n).time = begin.toNat)
    (blockOk : ((e.world n).state u).block root = .ok block)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    {checkpoint : Checkpoint}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (boostOk : computeProposerScore config source = .ok boost)
    (firstOk : addChecked parent.slot 1 = .ok first) (lastOk : subChecked slot 1 = .ok last)
    (beforeOk : subChecked block.slot 1 = .ok beforeBlock)
    (maximumOk : ((e.world n).state u).computeCommitteeWeightBetweenSlots config head source first
      last = .ok maximum)
    (parentParticipantsOk : ((e.world n).state u).getCommitteesBetweenSlots config head first
      beforeBlock = .ok parentParticipants)
    {shift : ℕ} {support discount adversary : Gwei} (registry : source.RegistryIndexable)
    (aligned : EffectiveBalancesAligned source)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The score of the pending node of `root` in the tally of `source` is `support`.
    (supportOk : ((e.world n).state u).scoreFromTally (((e.world n).state u).tallyVotes source)
      { root } = .ok support)
    (discountOk : ((e.world n).state u).computeEmptySlotSupportDiscount config head source root =
      .ok discount)
    (adversaryOk : ((e.world n).state u).getAdversarialWeight config head source root =
      .ok adversary)
    -- The margin pays twice the receivers' voter loss bound `B` on top of the drift's `shift`.
    {B : ℕ}
    (chargedMarginLt : maximum.toNat + boost.toNat + 2 * adversary.toNat + (shift + 2 * B) <
      discount.toNat + 2 * support.toNat)
    (callerTime : (e.world n).time ≤ time)
    (sourceReads : SourceWindowReadsAbove (e := e) block.parentRoot parent n time source)
    (drift : WindowMarginDriftNear (e := e) block.parentRoot parent n time checkpoint source
      shift)
    {finish : Slot}
    (reserve : SourceWindowReserve (J := J) (config := config) ((e.world n).state u) head source
      first finish)
    {x : ValidatorIndex} (reference : x ∈ J) {m : ℕ} (referenceTime : time ≤ (e.world m).time)
    (referenceUpToDate : UpToDate config checks sources (e.world m).time ((e.world m).view x)
      ((e.world m).state x))
    {referenceSlot : Slot}
    (referenceSlotOk : ((e.world m).state x).getCurrentSlot config = .ok referenceSlot)
    (finishOk : subChecked referenceSlot 1 = .ok finish)
    {horizon : Epoch}
    (bounded : HonestStoreEpochsBounded (e := e) horizon time)
    (roots : HeldBlockStateRootsNonzero (e := e) time)
    (unslashed : HonestCountedStatesUnslashed (e := e) time)
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    -- From PQ the preset has the ring window (`RingWindow.mainnet`, `RingWindow.minimal`).
    (ringWindow : .pq ≤ fork → RingWindow preset)
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (heldEarly : HeldStatesBeforeUpgrade (e := e) time)
    (enough : HeldRunStakeFloor (e := e) pre horizon time)
    (terminal : HeldTerminalStakeFloor (e := e) horizon time)
    (headDescends : ((e.world n).state u).isAncestor { root := head } { root } = .ok true)
    {historical : Root} {callerEpoch historicalEpoch : Epoch} {epochStart : Slot}
    {epochStartTime : UInt64}
    (historicalBelow : ((e.world n).state u).isAncestor { root := block.parentRoot }
      { root := historical } = .ok true)
    (callerEpochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok callerEpoch)
    (historicalEpochOk : ((e.world n).state u).getBlockEpoch historical = .ok historicalEpoch)
    (near : callerEpoch.toNat ≤ historicalEpoch.toNat + 1)
    (epochStartOk : computeStartSlotAtEpoch preset callerEpoch = .ok epochStart)
    (epochStartTimeOk : computeTimeAtSlotMs config genesisTimeMs epochStart = .ok epochStartTime)
    (historyCovers : HonestHeadsCover (e := e) historical epochStartTime.toNat (e.world n).time)
    (absent : AnchorParentAbsent (e := e) time)
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1))
    (fit : config.CommitteeWindowsFit preset)
    {anchorEpoch : Epoch} {margin : ℕ}
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    (pinned : JustifiedPinnedAt (e := e) anchorEpoch margin 0 time u n)
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (delay : preset.InclusionDelayPositive)
    (byzantine : ByzantineCountedStake (e := e) anchorEpoch 0 time)
    (included : TargetIncluded (e := e) time)
    (quorumDrift : QuorumDriftWithin (e := e) horizon time)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (incrementPositive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    {fcr : FastConfirmationStore} {headOfCall : ForkChoiceNode} {startRoot : Root}
    {chain later : List Root}
    (headOk : ((e.world n).state u).getHead config = .ok headOfCall)
    (headEq : headOfCall.root = head)
    (inputs : CallCheckpointInputs (e := e) margin anchor.finalizedCheckpoint.root u n fcr
      headOfCall startRoot root)
    (walked : ((e.world n).state u).getAncestorRoots head startRoot = .ok (chain ++ root :: later))
    (realized : AcceptedRealizedRecent ((e.world n).state u) (chain ++ [root]))
    (realizedHead : AcceptedRealizedHead ((e.world n).state u) config head (chain ++ [root]))
    (startCovers : HonestHeadsCover (e := e) startRoot (e.world n).time (time + 1))
    -- An assumption here: near receivers justified by the call's epoch read the source checkpoint.
    --
    -- The confirmation step derives it for each walked member.
    (reads : NearJustifiedReadsSource (e := e) block.parentRoot parent n time checkpoint
      (computeEpochAtSlot preset slot))
    (exits : ReceiverWindowExitsNear (e := e) (computeEpochAtSlot preset parent.slot) source first
      (e.world n).time time)
    (late : LateDutyMajority (e := e) (computeEpochAtSlot preset parent.slot)
      (e.world n).time time)
    -- From Gloas, the anchor's registry must leave room up to the horizon.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- From Gloas, the head-weight bundle must fit.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, each honest justified state must bound weak-head weights by `2 * 10^17` Gwei.
    (supply : .glamsterdam ≤ fork → CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) time)
    -- From PQ the preset's seed lookahead keeps attesting sets well formed.
    (lookahead : .pq ≤ fork → preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ each caller's window of an epoch reads and covers its active validators:
    --
    -- an open premise (PQ-FORK).
    (callerWindows : CallerEpochWindowsRead (e := e) time)
    -- From PQ the near receivers' committee windows read, an open assumption on the run.
    (windowsRead : .glamsterdam ≤ fork →
      ReceiverCommitteeWindowsRead (e := e) block.parentRoot parent n time)
    -- From PQ voters active before a far target are in the head's window, an open assumption.
    (activeVoters : ActiveVotersInHeadWindow (e := e) block.parentRoot (e.world n).time time)
    -- From PQ SourceWindowMargin's reads of the near windows' counts.
    (counts : .pq ≤ fork →
      NearWindowCounts (e := e) block.parentRoot parent u n head time)
    -- From PQ the receivers lose at most `B` of the caller's voters of the source.
    (lossBound : .pq ≤ fork → VoterLossWithin (e := e) block.parentRoot parent u n source B time) :
    (RootViable (e := e) root (e.world n).time time ∨
      HonestCollision (e := e) time ∨
      HistoricalDirectSafetyEvidence (e := e) pre time ∨
      CrossStoreJustifiedEvidence (e := e) pre time ∨
        HeldStateFinalityEvidence (e := e) pre time) ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr collision
  have keys : NoLegacyKeyCollision pre := collision
  refine .inl ?_
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have ⟨anchored, anchorSlot, anchorBoundary, start⟩ := anchorCtx
  have marginLt : maximum.toNat + boost.toNat + 2 * adversary.toNat + shift <
      discount.toNat + 2 * support.toNat := by omega
  rcases (e.honestHeadsCover_of_checked_call (ringWindow := ringWindow) (room := room)
      (weights := weights) (lookahead := lookahead)
      (windowsRead := windowsRead) (activeVoters := activeVoters)
      (counts := counts) (lossBound := lossBound) (callerWindows := callerWindows)
      (supply := supply)
      minLookahead maxLookahead ring half votes dutyCtx windows newVoters
      anchorCtx sound caller callerUpToDate slotOk beginOk timeEq blockOk parentOk
      sourceOk boostOk firstOk lastOk beforeOk maximumOk parentParticipantsOk registry aligned
      increment supportOk discountOk adversaryOk chargedMarginLt callerTime sourceReads drift
        reserve
      reference referenceTime referenceUpToDate referenceSlotOk finishOk bounded roots unslashed
      ceiling scoreFits parameters genesis pre possessed heldEarly enough terminal headDescends
      historicalBelow callerEpochOk historicalEpochOk near epochStartOk epochStartTimeOk
      historyCovers absent parentCovers fit anchorEpochOk pinned anchorHeader anchorZero delay
      byzantine included quorumDrift anchorGenesis incrementPositive headOk headEq inputs walked
      realized realizedHead startCovers reads exits late).resolve_right keys with
    cover | alternatives
  swap
  · exact .inr alternatives
  subst headEq
  rcases viableAt_or_alternative_of_checked_call (ringWindow := ringWindow) (room := room)
      (weights := weights)
      (lookahead := lookahead)
      (callerWindows := callerWindows) (supply := supply) minLookahead maxLookahead ring votes
      dutyCtx windows fit anchorCtx sound
      caller callerUpToDate slotOk beginOk timeEq blockOk parentOk firstOk lastOk maximumOk
      registry aligned increment supportOk discountOk adversaryOk marginLt callerTime reserve
      reference referenceTime referenceUpToDate referenceSlotOk finishOk bounded roots unslashed
      parameters genesis pre possessed keys heldEarly enough terminal headDescends historicalBelow
      callerEpochOk
      historicalEpochOk near absent anchorEpochOk pinned anchorHeader anchorZero delay byzantine
      included quorumDrift anchorGenesis incrementPositive headOk inputs walked realized
      realizedHead startCovers ceiling scoreFits with
    viable | alternatives
  swap
  · exact .inr alternatives
  -- Each up-to-date honest store has a head, and its coverage before that time gives the root.
  obtain ⟨viable, exist⟩ := viable
  refine .inl fun w receiver k nodes low high upToDate tree => ?_
  obtain ⟨hd, hdOk⟩ := exist w receiver k low high upToDate
  exact (viable (e.world k).time low high
    (fun earlier lower upper => cover earlier lower (by omega)) w receiver k nodes hd rfl upToDate
    hdOk tree).imp_right And.left

end EthLib.Consensus.Models.Network
