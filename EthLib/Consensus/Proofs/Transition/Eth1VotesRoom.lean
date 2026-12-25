module

public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.PayloadInputs
-- The proofs use the private frame of the sync committees, which also keeps the votes.
import all EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: a chain leaves room for the vote of a block on the deposit contract

Before Heze each block adds one vote, and the votes restart when a voting period ends.

A slot holds at most one block, so the votes never outnumber the slots of the period so far.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- Before Heze, the votes are at most one for each slot of the period with a block so far.

The slot of the state counts only when the state holds its block. -/
def Eth1VotesWithin (state : BeaconState preset fork) : Prop :=
  ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size ≤
    state.slot.toNat %
        (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      if state.latestBlockHeader.slot = state.slot then 1 else 0

/-- **The votes leave room for that of a block**, when the state does not hold its block yet. -/
theorem Eth1VotesWithin.room (within : Eth1VotesWithin state)
    (positive : 0 < preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (fresh : state.latestBlockHeader.slot < state.slot) (before : fork < .hegota) :
    (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  have votes := within before
  rw [ite_eq_right (UInt64.ne_of_lt fresh)] at votes
  exact Nat.lt_of_le_of_lt votes (Nat.mod_lt _ positive)

/-- **A block keeps the bound on the votes**: it adds one vote, at a slot without a block. -/
theorem Eth1VotesWithin.processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (within : Eth1VotesWithin state)
    (computed : processBlock config checks engine state block = .ok after) :
    Eth1VotesWithin after := by
  intro before
  have slot := (frame_processBlock computed).slot
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  obtain ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk,
    votedOk⟩ := started
  rw [dite_eq_left before] at votedOk
  have paid : parented.eth1DataVotes = state.eth1DataVotes := by
    split at paidOk
    · exact (SameSyncCommittees.processParentExecutionPayload paidOk).2.2.2.2
    · cases paidOk
      rfl
  have header := (SameSyncCommittees.processBlockHeader headerOk).2.2.2.2
  have execution : executed.eth1DataVotes = headed.eth1DataVotes := by
    split at executionOk
    · exact (SameSyncCommittees.processBlockExecution executionOk).2.2.2.2
    · cases executionOk
      rfl
  have randao := (SameSyncCommittees.processRandao randaoOk).2.2.2.2
  have operations := (SameSyncCommittees.processOperations operated).1.2.2.2.2
  have tail : after.eth1DataVotes = last.eth1DataVotes := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      rfl
    · cases synced
      rfl
  have added := congrArg Array.size (processEth1Data_eq votedOk).1
  rw [randao, execution, header, paid, Array.size_push] at added
  -- The slot had no block before this one, and it has one now.
  obtain ⟨_, -, header'⟩ := latestBlockHeader_processBlock computed
  obtain ⟨atSlot, fresh, -⟩ := processBlock_parentRoot computed
  have votes := within before
  rw [ite_eq_right (UInt64.ne_of_lt (atSlot ▸ fresh))] at votes
  rw [slot, header', ite_eq_left atSlot, tail, operations, added]
  exact Nat.succ_le_succ votes

/-- An epoch stage other than the reset keeps the votes. -/
private theorem stage_votes {stage : EpochStage} (reset : stage ≠ .eth1Reset)
    (edge : EpochStage.Edge config checks stage state after) :
    after.eth1DataVotes = state.eth1DataVotes := by
  by_cases sync : stage = .syncCommittees
  · subst sync
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold Consensus.processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · subst edge
      rfl
  by_cases look : stage = .proposerLookahead
  · subst look
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · subst edge
      rfl
  by_cases window : stage = .ptcWindow
  · subst window
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · subst edge
      rfl
  · exact (SyncCommitteeKeys.stage_same sync look window reset edge).2.2.2.2

/-- A trace of stages without the reset keeps the slot and the votes. -/
private theorem trace_votes {stages : List EpochStage}
    (absent : EpochStage.eth1Reset ∉ stages)
    (trace : EpochTrace (EpochStage.action config checks) stages state after) :
    after.slot = state.slot ∧ after.eth1DataVotes = state.eth1DataVotes :=
  trace.transport (fun a b => b.slot = a.slot ∧ b.eth1DataVotes = a.eth1DataVotes)
    (fun _ => ⟨rfl, rfl⟩)
    (by
      intro _ _ _ one two
      exact ⟨two.1.trans one.1, two.2.trans one.2⟩)
    fun _ member _ _ computed =>
      have edge := EpochStage.action_cases.mp computed
      ⟨edge.slot_eq, stage_votes (by rintro rfl; exact absent member) edge⟩

/-- An epoch clears the votes when the next epoch starts a voting period, and else keeps them. -/
private theorem processEpoch_votes (before : fork < .hegota)
    (computed : processEpoch config checks state = .ok after) :
    ((getCurrentEpoch state).toNat + 1) % preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat = 0 ∧
        (after.eth1DataVotes before).data.size = 0 ∨
      ((getCurrentEpoch state).toNat + 1) % preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat ≠ 0 ∧
        after.eth1DataVotes = state.eth1DataVotes := by
  obtain ⟨middle, next, early, reset, late⟩ := processEpoch_cut .eth1Reset computed
  have first := trace_votes (by decide) early
  have last := trace_votes (by decide) late
  have edge := EpochStage.action_cases.mp reset
  simp only [EpochStage.Edge, before, ↓reduceDIte, processEth1DataReset, bind_ok_iff,
    liftAccessor_ok, liftArith, mapError_ok_iff] at edge
  obtain ⟨epoch, epochOk, edge⟩ := edge
  have epochEq : epoch.toNat = (getCurrentEpoch state).toNat + 1 := by
    have sum := (Uint64.addChecked_ok_iff.mp epochOk).2
    simpa only [getCurrentEpoch, first.1, UInt64.toNat_one] using sum
  have starts : epoch % preset.EPOCHS_PER_ETH1_VOTING_PERIOD = 0 ↔
      ((getCurrentEpoch state).toNat + 1) % preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat = 0 := by
    rw [← epochEq, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_zero]
  split at edge
  · cases edge
  split at edge
  · rename_i period
    cases edge
    exact .inl ⟨starts.mp period, by rw [last.2]; rfl⟩
  · rename_i period
    cases edge
    exact .inr ⟨fun zero => period (starts.mpr zero), last.2.trans first.2⟩

/-- The position after one that does not end a cycle is one more. -/
private theorem succ_mod_of_ne {position cycle : Nat} (inside : (position + 1) % cycle ≠ 0) :
    position % cycle + 1 = (position + 1) % cycle := by
  rcases Nat.eq_zero_or_pos cycle with rfl | positive
  · simp
  have below := Nat.mod_lt position positive
  rw [Nat.add_mod_eq_add_mod_right 1 (Nat.mod_mod position cycle).symm] at inside ⊢
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt below) with less | last
  · exact (Nat.mod_eq_of_lt less).symm
  · exact absurd (by rw [show position % cycle + 1 = cycle from last, Nat.mod_self]) inside

/-- A slot takes the votes within the slots of the period before the new slot. -/
private theorem advanceSlot_votes (before : fork < .hegota)
    (within : Eth1VotesWithin state)
    (computed : advanceSlot config checks state = .ok after) :
    (after.eth1DataVotes before).data.size ≤ after.slot.toNat %
      (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
  have cached : run.cached.eth1DataVotes = state.eth1DataVotes ∧
      run.cached.slot = state.slot := by
    rw [same]
    exact ⟨rfl, rfl⟩
  have old : (state.eth1DataVotes before).data.size ≤ state.slot.toNat %
      (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) + 1 :=
    Nat.le_trans (within before) (Nat.add_le_add_left (by split <;> decide) _)
  have next := run.next_toNat
  show (run.epoched.eth1DataVotes before).data.size ≤ run.next.toNat % _
  rw [next]
  -- When the new slot does not start a period, its position is one more.
  have moved (inside : (state.slot.toNat + 1) %
      (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) ≠ 0)
      (kept : run.epoched.eth1DataVotes = state.eth1DataVotes) :
      (run.epoched.eth1DataVotes before).data.size ≤ (state.slot.toNat + 1) %
        (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [kept]
    exact Nat.le_trans old (Nat.le_of_eq (succ_mod_of_ne inside))
  obtain ⟨boundary, epochOk⟩ | ⟨inside, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have ahead := nextSlot_epoch_of_boundary next boundary
    have epoch : (getCurrentEpoch run.cached).toNat =
        state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      rw [getCurrentEpoch_toNat, cached.2]
    rcases processEpoch_votes before epochOk with ⟨-, cleared⟩ | ⟨period, kept⟩
    · rw [cleared]
      exact Nat.zero_le _
    · refine moved (fun zero => period ?_) (kept.trans cached.1)
      rw [epoch, ← ahead, next]
      rw [Nat.mul_comm] at zero
      rw [← Nat.mod_mul_right_div_self, zero, Nat.zero_div]
  · refine moved (fun zero => inside ?_) (by rw [unchanged]; exact cached.1)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, next, UInt64.toNat_zero]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero zero))

/-- An upgrade up to Gloas keeps the votes. -/
private theorem upgradeNext_votes {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post)
    (before : post.val.fork < .hegota) :
    (post.val.state.eth1DataVotes before).data.size =
      (pre.state.eth1DataVotes (Nat.lt_trans post.property before)).data.size := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, translated, _, rfl⟩ := upgradeToAltair_ok upgraded
    obtain ⟨_, rfl, -⟩ := foldlM_translateAttestation translated
    rfl
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    rfl
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, _, queued, compounded⟩ := upgraded
    have same := (SameSyncCommittees.foldlM
      (fun _ _ _ ok => SameSyncCommittees.queuePreActivation ok) queued).trans
      (SameSyncCommittees.foldlM (fun _ _ _ ok => SameSyncCommittees.queueCompoundingExcess ok)
        compounded)
    rw [congrFun same.2.2.2.2 before]
    rfl
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    rfl
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToGloas, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, onboarded⟩ := upgraded
    obtain ⟨⟨_, _, rfl⟩, _⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    rfl
  case glamsterdam | hegota =>
    -- The upgrade returns Heze or a later fork.
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact absurd before (by dsimp only; decide)
  all_goals simp only [upgradeNext] at ok; cases ok

/-- **A slot keeps the bound on the votes**, across upgrades. -/
theorem Eth1VotesWithin.advanceSlotAcross {x y : ForkedBeaconState preset}
    (within : Eth1VotesWithin x.state) (computed : advanceSlotAcross config checks x = .ok y) :
    Eth1VotesWithin y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp computed
  have bound := processUpgrades_induction (property := fun s : ForkedBeaconState preset =>
      ∀ before : s.fork < .hegota, (s.state.eth1DataVotes before).data.size ≤
        s.state.slot.toNat %
          (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat))
    (forked := ⟨x.fork, advanced⟩)
    (fun held ok before => by
      rw [upgradeNext_votes ok before, (upgradeFrame_upgradeNext ok).slot]
      exact held _)
    (fun before => advanceSlot_votes before within slotOk) upgrades
  exact fun before => Nat.le_trans (bound before) (Nat.le_add_right _ _)

/-- A genesis state holds no vote. -/
private theorem genesis_votes {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (before : g.fork < .hegota) : (g.state.eth1DataVotes before).data.size = 0 := by
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  obtain ⟨_, _, _, _, _, depositedOk, activatedOk, same⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  rw [same]
  have deposited := foldlM_ok_invariant
    (fun s => (s.eth1DataVotes before).data.size = 0)
    (fun _ _ _ empty ok => by
      simp only [genesisDeposit, bind_ok_iff] at ok
      obtain ⟨_, _, ok⟩ := ok
      exact (writesRegistry_processDeposit ok).keeps
        (R := fun a b => (a.eth1DataVotes before).data.size = 0 →
          (b.eth1DataVotes before).data.size = 0) (fun _ _ => id) empty) rfl depositedOk
  exact foldlM_ok_invariant (fun s => (s.eth1DataVotes before).data.size = 0)
    (fun _ _ _ empty ok => by
      simp only [activateAtGenesis, bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, _, _, _, _, set⟩ := ok
      exact (writesRegistry_setValidatorAt set).keeps
        (R := fun a b => (a.eth1DataVotes before).data.size = 0 →
          (b.eth1DataVotes before).data.size = 0) (fun _ _ => id) empty) deposited activatedOk

/-- **In a state that a run from genesis reaches, the votes are within the slots of the period.** -/
theorem Run.eth1VotesWithin {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : Eth1VotesWithin x.state := by
  induction run with
  | nil =>
    exact fun before => Nat.le_trans (Nat.le_of_eq (genesis_votes genesis before)) (Nat.zero_le _)
  | snoc _ step ih =>
    cases step with
    | slot ok => exact ih.advanceSlotAcross ok
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact ih.processBlock blockRun.processedOk

end EthLib.Consensus
