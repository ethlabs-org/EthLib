module

public import EthLib.Consensus.Proofs.Transition.IncludedJustification
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.HistoryRun

/-!
# Proofs: finality when votes for the second epoch arrive in the third

A vote from the last slot of an epoch can only be included in the following epoch.

From Deneb, [EIP-7045] allows any vote to be included through the end of the following epoch.

By [Gasper, §8.5], the third epoch finalizes the first unless both later epochs reach quorum.

[EIP-7045]: https://eips.ethereum.org/EIPS/eip-7045#extended-max-inclusion-slot
[Gasper, §8.5]: https://arxiv.org/pdf/2003.03052v3#page=28
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The current target balance reaches two thirds of the total, each at least one increment.

Before PQ both balances are over the active validators, and from PQ over the core. -/
def CurrentTargetQuorum (state : BeaconState preset fork) : Prop :=
  ∃ (indices : List ValidatorIndex) (total balance : Gwei),
    justificationTargetIndices state (getCurrentEpoch state) = .ok indices ∧
    (if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state) =
      .ok total ∧
    getTotalBalance state indices = .ok balance ∧
    2 * total.toNat ≤ 3 * balance.toNat

/-- The slot step weighs the target votes and balances of the state before caching roots. -/
private theorem weighing_step {x y : ForkedBeaconState preset}
    -- The step succeeds.
    (step : advanceSlotAcross config checks x = .ok y)
    -- The slot is the last of its epoch.
    (lastSlot : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The epoch is past the genesis exceptions.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch x.state)
    -- The fork is Altair or later, so caching roots keeps the participation flags.
    (altair : .altair ≤ x.fork) :
    -- The step caches roots, then weighs three balances.
    ∃ (writes : SlotWrites preset x.fork) (justified : BeaconState preset x.fork)
        (indices : List ValidatorIndex) (total previous current : Gwei),
      processSlot x.state = .ok (writes.apply x.state) ∧
      weighJustificationAndFinalization (writes.apply x.state) total previous current =
        .ok justified ∧
      -- It compares the previous target balance with the total for the current epoch.
      --
      -- That total is the active balance before PQ, and the balance of the core from PQ.
      justificationTargetIndices x.state (getPreviousEpoch x.state) = .ok indices ∧
      (if pq : .pq ≤ x.fork then getTotalCoreBalance x.state pq
        else getTotalActiveBalance x.state) = .ok total ∧
      getTotalBalance x.state indices = .ok previous ∧
      -- The current test uses the entire set of current target voters.
      (CurrentTargetQuorum x.state ↔ 2 * total.toNat ≤ 3 * current.toNat) ∧
      -- The rest of the step keeps the three checkpoints and the bits.
      y.state.previousJustifiedCheckpoint = justified.previousJustifiedCheckpoint ∧
      y.state.currentJustifiedCheckpoint = justified.currentJustifiedCheckpoint ∧
      y.state.justificationBits = justified.justificationBits ∧
      y.state.finalizedCheckpoint = justified.finalizedCheckpoint := by
  obtain ⟨cached, justified, cachedOk, computed, -, kept⟩ :=
    advanceSlotAcross_justification_steps step lastSlot
  obtain ⟨writes, rfl⟩ := processSlot_ok cachedOk
  rcases processJustificationAndFinalization_reads computed with ⟨tooEarly, -⟩ | ⟨-, indices,
    voters, total, previous, current, prevOk, currOk, totalOk, previousOk, currentOk, weighed⟩
  · exact absurd tooEarly (UInt64.not_le.mpr late)
  have targets : justificationTargetIndices (writes.apply x.state) =
      justificationTargetIndices x.state := by
    funext epoch
    unfold justificationTargetIndices targetIndices
    simp only [altair, ↓reduceDIte]
    rfl
  rw [targets] at prevOk currOk
  refine ⟨writes, justified, indices, total, previous, current, cachedOk, weighed, prevOk,
    totalOk, previousOk, ?_, kept⟩
  change justificationTargetIndices x.state (getCurrentEpoch x.state) = .ok voters at currOk
  change (if pq : .pq ≤ x.fork then getTotalCoreBalance x.state pq
    else getTotalActiveBalance x.state) = .ok total at totalOk
  change getTotalBalance x.state voters = .ok current at currentOk
  simp [CurrentTargetQuorum, currOk, totalOk, currentOk]

/-- The checked products give the inclusive two-thirds test on natural numbers. -/
private theorem threshold_le_iff {total target threshold weight : Gwei}
    (thresholdOk : mulChecked total 2 = .ok threshold)
    (weightOk : mulChecked target 3 = .ok weight) :
    threshold ≤ weight ↔ 2 * total.toNat ≤ 3 * target.toNat := by
  rw [UInt64.le_iff_toNat_le, (mulChecked_ok_iff.mp thresholdOk).2,
    (mulChecked_ok_iff.mp weightOk).2]
  simp [Nat.mul_comm]

variable {state after : BeaconState preset fork}

/-- Only a current quorum can replace the checkpoint justified one epoch ago. -/
private theorem middle_weighing {total previous current : Gwei}
    -- The second epoch ends with a successful weighing.
    (weighed : weighJustificationAndFinalization state total previous current = .ok after)
    -- The first epoch passed its own test.
    (bit : state.justificationBits.bits[0] = true)
    -- The state still reads the root of that checkpoint.
    (root : getBlockRoot state (getPreviousEpoch state) = .ok state.currentJustifiedCheckpoint.root)
    -- The checkpoint belongs to the previous epoch.
    (epoch : state.currentJustifiedCheckpoint.epoch = getPreviousEpoch state)
    {nextRoot : Root}
    -- The state reads the root of the second epoch.
    (read : getBlockRoot state (getCurrentEpoch state) = .ok nextRoot) :
    -- The first epoch keeps its bit even if it fails the new test.
    after.justificationBits.bits[1] = true ∧
      -- A quorum for the second epoch replaces the checkpoint with its own.
      after.currentJustifiedCheckpoint = if 2 * total.toNat ≤ 3 * current.toNat then
        { epoch := getCurrentEpoch state, root := nextRoot }
      else state.currentJustifiedCheckpoint := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at weighed
  obtain ⟨_, _, threshold, thresholdOk, first, firstOk, currentWeight,
    currentOk, second, secondOk, _, _, _, _, _, _, _, _, rfl⟩ := weighed
  refine ⟨by simp [shiftJustificationBits, bit], ?_⟩
  -- Justifying the previous epoch again writes back the same root.
  have same : first = state.currentJustifiedCheckpoint := by
    rcases justifyCheckpoint_ok firstOk with ⟨-, firstEpoch, firstRoot⟩ | ⟨-, same⟩
    · rw [root, Except.ok.injEq] at firstRoot
      cases first
      simp only at firstEpoch firstRoot
      rw [firstEpoch, ← epoch, ← firstRoot]
    · exact same
  have test := threshold_le_iff thresholdOk currentOk
  simp only [← test]
  by_cases passed : threshold ≤ currentWeight
  · simp [justifyCheckpoint, passed, read, liftAccessor, Except.mapError, bind, Except.bind,
      pure, Except.pure] at secondOk
    simp [passed, ← secondOk]
  · simp [justifyCheckpoint, passed, pure, Except.pure] at secondOk
    simp [passed, ← secondOk, same]

/-- When case 2 applies, only case 4 can finalize a newer checkpoint. -/
private theorem last_weighing {total previous current : Gwei}
    -- The third epoch ends with a successful weighing.
    (weighed : weighJustificationAndFinalization state total previous current = .ok after)
    -- The first epoch still has its bit.
    (bit : state.justificationBits.bits[1] = true)
    -- The old previous justified checkpoint is two epochs back.
    (gap : state.previousJustifiedCheckpoint.epoch.toNat + 2 = (getCurrentEpoch state).toNat)
    -- The old current justified checkpoint is either the same or one epoch newer.
    (recent : state.currentJustifiedCheckpoint = state.previousJustifiedCheckpoint ∨
      state.currentJustifiedCheckpoint.epoch.toNat + 1 = (getCurrentEpoch state).toNat)
    -- The votes for the second epoch now reach quorum.
    (quorum : 2 * total.toNat ≤ 3 * previous.toNat) :
    -- Case 3 or 4 selects the old current checkpoint with a current quorum, case 2 otherwise.
    after.finalizedCheckpoint = if 2 * total.toNat ≤ 3 * current.toNat then
      state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint := by
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at weighed
  obtain ⟨previousWeight, previousOk, threshold, thresholdOk, _, _, currentWeight, currentOk,
    _, _, _, _, b, bOk, c, cOk, d, dOk, rfl⟩ := weighed
  have passed := (threshold_le_iff thresholdOk previousOk).mpr quorum
  have test := threshold_le_iff thresholdOk currentOk
  -- A sum equal to the current epoch fits in 64 bits.
  have fires {source offset : Epoch} {result : Bool}
      (computed : finalizes true source offset (getCurrentEpoch state) = .ok result)
      (distance : source.toNat + offset.toNat = (getCurrentEpoch state).toNat) :
      result = true := by
    have sumOk : addChecked source offset = .ok (getCurrentEpoch state) :=
      addChecked_ok_iff.mpr ⟨by rw [distance]; exact (getCurrentEpoch state).toNat_lt,
        distance.symm⟩
    simpa [finalizes, liftArith, sumOk, pure, Except.pure, Except.mapError, liftAccessor,
      bind, Except.bind] using computed.symm
  -- Bits 1 and 2 now record the second and first epochs, so case 2 applies.
  simp [passed, shiftJustificationBits, bit] at bOk cOk dOk
  have caseTwo := fires bOk (by simpa using gap)
  simp only [← test]
  by_cases now : threshold ≤ currentWeight
  · rcases recent with same | newer
    · -- Case 3 can only select the checkpoint that case 2 already selected.
      simp [now] at cOk
      have caseThree := fires cOk (by simpa [same] using gap)
      simp [now, caseThree]
    · -- Case 4 selects the newer checkpoint.
      simp [now] at dOk
      have caseFour := fires dOk (by simpa using newer)
      simp [now, caseFour]
  · -- Without bit 0 neither of the last two rules applies.
    simp [now, finalizes, pure, Except.pure] at cOk dOk
    simp [now, caseTwo, cOk, dOk]

/-- A run keeps a readable epoch root until the end of the following epoch. -/
private theorem Run.keeps_recent_root {x y : ForkedBeaconState preset}
    -- The two states belong to one run.
    (run : Run config checks x y)
    -- The history stores at least two epochs of roots.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {epoch : Epoch}
    -- The last state is at most one epoch past the target.
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1) {root : Root}
    -- The first state can read the target root.
    (read : getBlockRoot x.state epoch = .ok root) :
    -- The last state reads that same root.
    getBlockRoot y.state epoch = .ok root := by
  obtain ⟨start, startOk, recorded⟩ := getBlockRoot_ok_iff.mp read
  obtain ⟨before, fits, -, entry⟩ := getBlockRootAtSlot_ok_iff.mp recorded
  -- The final slot precedes the start of the second epoch after the target.
  have within : y.state.slot.toNat ≤ start.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    rw [(mulChecked_ok_iff.mp startOk).2]
    exact (slot_lt_epoch_add_historical_of_le preset.slotsPerEpoch_toNat_pos 1 window recent).le
  -- The first read gives the overflow bound and the run keeps the entry for this slot.
  have kept := run.blockRoots_of_lt (UInt64.lt_iff_toNat_lt.mpr before) within
  exact getBlockRoot_ok_iff.mpr ⟨start, startOk, getBlockRootAtSlot_ok_iff.mpr
    ⟨before.trans_le (slot_le_of_chainSteps run.chainSteps), fits, within, kept.trans entry⟩⟩

/-- Voters whose target votes the run includes are among the previous target voters. -/
private theorem Run.counted_previous {first last : ForkedBeaconState preset}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run starts at Altair or later.
    (run : Run config checks first last) (altair : .altair ≤ first.fork)
    -- The target is one epoch back.
    {epoch : Epoch} (next : (getCurrentEpoch last.state).toNat = epoch.toNat + 1)
    -- The last state reads its root.
    {root : Root} (read : getBlockRoot last.state epoch = .ok root)
    {voters : Finset ValidatorIndex}
    -- Each voter has a vote for this root in the run.
    (included : ∀ v ∈ voters, run.IncludesTargetVote { epoch, root } v)
    -- No voter is slashed at the end of the run.
    (unslashed : ∀ v ∈ voters,
      (last.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- From PQ, each voter is in the core of the target epoch, read on the last state.
    (core : .pq ≤ last.fork → ∀ v ∈ voters, v ∈ justificationVoters last.state epoch)
    {indices : List ValidatorIndex}
    -- The previous target indices are those that justification reads.
    (computed : justificationTargetIndices last.state (getPreviousEpoch last.state) = .ok indices) :
    -- Those indices include all the voters.
    voters ⊆ indices.toFinset := by
  have prev : epoch = getPreviousEpoch last.state := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat, next]
    omega
  subst epoch
  have differ : getPreviousEpoch last.state ≠ getCurrentEpoch last.state := by
    intro eq
    rw [eq] at next
    omega
  have late : .altair ≤ last.fork := Nat.le_trans altair (fork_le_of_chainSteps run.chainSteps)
  obtain ⟨targets, targetsOk, kept⟩ := bind_ok_iff.mp computed
  have readFlags : getUnslashedParticipatingIndices last.state late TIMELY_TARGET_FLAG_INDEX
      (getPreviousEpoch last.state) = .ok targets := by
    unfold targetIndices at targetsOk
    rw [dite_eq_left late] at targetsOk
    exact liftAccessor_ok.mp targetsOk
  intro voter member
  have flagged := run.hasTargetFlag_of_included apart altair next.le read
    (included voter member)
  rw [beq_eq_false_iff_ne.mpr differ] at flagged
  obtain ⟨flags, found, set⟩ := flagged
  obtain ⟨validator, ok, clean⟩ := Option.map_eq_some_iff.mp (unslashed voter member)
  -- An active voter with the flag of the target epoch is among the targets of that epoch.
  have listed (active : voter ∈ getActiveValidatorIndices last.state
      (getPreviousEpoch last.state)) : voter ∈ targets :=
    mem_getUnslashedParticipatingIndices_of_recent_flag false readFlags differ active
      (getValidator_eq_ok_iff.mpr ok) clean found set
  by_cases pq : .pq ≤ last.fork
  · -- From PQ justification keeps the targets in the core, which is part of the attesting set.
    have weighed := core pq voter member
    have member := listed (mem_active_of_mem_justificationVoters pq weighed)
    simp only [pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at kept
    obtain ⟨attestingSet, setOk, rfl⟩ := kept
    simp only [justificationVoters, pq, ↓reduceDIte, setOk] at weighed
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨member, by simpa using weighed⟩)
  · simp only [pq, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at kept
    subst indices
    exact List.mem_toFinset.mpr (listed (run.targetFlag_of_included apart altair
      (Nat.lt_of_not_le pq) next.le read (included voter member)).1)

open scoped Classical in
/-- The second step keeps the first checkpoint and records whether the second replaces it. -/
private theorem middle_step {x y : ForkedBeaconState preset}
    -- The step advances to the third epoch.
    (step : advanceSlotAcross config checks x = .ok y)
    -- The step starts at the last slot.
    (lastSlot : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Justification runs and uses participation flags.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch x.state) (altair : .altair ≤ x.fork)
    -- Both roots are still in the history.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The previous root agrees with the current justified checkpoint.
    (read : getBlockRoot x.state (getPreviousEpoch x.state) =
      .ok x.state.currentJustifiedCheckpoint.root)
    -- The current root belongs to the second epoch.
    {nextRoot : Root} (nextRead : getBlockRoot x.state (getCurrentEpoch x.state) = .ok nextRoot)
    -- The first epoch was justified at its own end.
    (bit : x.state.justificationBits.bits[0] = true)
    -- That checkpoint is now one epoch back.
    (epoch : x.state.currentJustifiedCheckpoint.epoch = getPreviousEpoch x.state) :
    -- The previous checkpoint is now the first one and bit 1 is set.
    y.state.previousJustifiedCheckpoint = x.state.currentJustifiedCheckpoint ∧
      y.state.justificationBits.bits[1] = true ∧
      -- The second epoch takes the current checkpoint exactly when it reaches quorum.
      y.state.currentJustifiedCheckpoint = if CurrentTargetQuorum x.state then
        { epoch := getCurrentEpoch x.state, root := nextRoot }
      else x.state.currentJustifiedCheckpoint := by
  obtain ⟨writes, justified, _, _, _, _, cached, weighed, -, -, -, test, prev, curr, bits, -⟩ :=
    weighing_step step lastSlot late altair
  have keep {e : Epoch} (near : (getCurrentEpoch x.state).toNat ≤ e.toNat + 1) :=
    getBlockRoot_processSlot cached
      (slot_lt_epoch_add_historical_of_le preset.slotsPerEpoch_toNat_pos 1 window near)
  have near : (getCurrentEpoch x.state).toNat ≤ (getPreviousEpoch x.state).toNat + 1 := by
    rw [getPreviousEpoch_toNat]
    omega
  have prevRead := (keep near).trans read
  have currRead := (keep (Nat.le_succ _)).trans nextRead
  obtain ⟨shifted, checkpoint⟩ := middle_weighing weighed bit prevRead epoch currRead
  rw [prev, (weighJustificationAndFinalization_checkpoints weighed).1, bits, curr]
  refine ⟨rfl, shifted, ?_⟩
  simp only [test]
  exact checkpoint

open scoped Classical in
/-- The first checkpoint is final unless both later epochs reach quorum at their own ends. -/
theorem Run.finalized_of_delayed_included
    {first last midFirst mid thirdFirst third after : ForkedBeaconState preset}
    -- The history holds the roots of two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first run goes from `first` to `last`, and `last` is in Altair or a later fork.
    (run : Run config checks first last) (altair : .altair ≤ last.fork)
    -- It stays in one epoch.
    (sameEpoch : getCurrentEpoch first.state = getCurrentEpoch last.state)
    -- It ends at the last slot of that epoch.
    (lastSlot : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- That epoch is past the first two.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last.state)
    -- Its last state reads `root` as the block root of its epoch.
    {root : Root} (rootOk : getBlockRoot last.state (getCurrentEpoch last.state) = .ok root)
    {voters : Finset ValidatorIndex}
    -- Its blocks include a vote of each voter for that epoch at `root`.
    (included :
      ∀ v ∈ voters, run.IncludesTargetVote { epoch := getCurrentEpoch last.state, root } v)
    -- No voter is slashed at its last state.
    (unslashed : ∀ v ∈ voters,
      (last.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- From PQ, each voter is in the core of the epoch, read on the last state.
    (core : .pq ≤ last.fork → ∀ v ∈ voters,
      v ∈ justificationVoters last.state (getCurrentEpoch last.state))
    -- The voters hold two thirds of the stake that justification weighs for the epoch.
    --
    -- That is the active stake before PQ and the core stake from PQ.
    (quorum : 2 * stake (fun index => balanceAt last.state index.toNat)
        (justificationVoters last.state (getCurrentEpoch last.state)).toFinset ≤
      3 * stake (fun index => balanceAt last.state index.toNat) voters)
    -- The slot step at its last slot starts the next epoch.
    (advanced : advanceSlotAcross config checks last = .ok midFirst)
    -- The second run starts immediately after that step.
    (middle : Run config checks midFirst mid)
    -- It stays in one epoch.
    (midSame : getCurrentEpoch midFirst.state = getCurrentEpoch mid.state)
    -- It ends at the last slot of the second epoch.
    (midSlot : (mid.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Its last state reads the root of the second epoch.
    {nextRoot : Root} (nextRootOk : getBlockRoot mid.state (getCurrentEpoch mid.state) =
      .ok nextRoot)
    -- The next step starts the third epoch.
    (midStep : advanceSlotAcross config checks mid = .ok thirdFirst)
    -- The third run starts immediately after that step.
    (tail : Run config checks thirdFirst third)
    -- It stays in the third epoch.
    (thirdSame : getCurrentEpoch thirdFirst.state = getCurrentEpoch third.state)
    -- It ends at the last slot of that epoch.
    (thirdSlot : (third.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    {nextVoters : Finset ValidatorIndex}
    -- For each voter, a block in either epoch includes a vote for the second checkpoint.
    (delayed : ∀ v ∈ nextVoters, ((middle.snoc (.slot midStep)).append tail).IncludesTargetVote
      { epoch := getCurrentEpoch mid.state, root := nextRoot } v)
    -- The voters are unslashed at the end of the third epoch.
    (clean : ∀ v ∈ nextVoters,
      (third.state.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- From PQ, they are in the core of the second epoch, read at the end of the third.
    (nextCore : .pq ≤ third.fork → ∀ v ∈ nextVoters,
      v ∈ justificationVoters third.state (getCurrentEpoch mid.state))
    -- Their effective balances cover two thirds of the stake weighed for the third epoch.
    --
    -- That is its active stake before PQ and the stake of its own core from PQ.
    (enough : 2 * stake (fun index => balanceAt third.state index.toNat)
        (justificationVoters third.state (getCurrentEpoch third.state)).toFinset ≤
      3 * stake (fun index => balanceAt third.state index.toNat) nextVoters)
    -- The third epoch ends successfully.
    (thirdStep : advanceSlotAcross config checks third = .ok after) :
    -- Only two current quorums in the last two epochs can advance finality to the second root.
    after.state.finalizedCheckpoint =
      if CurrentTargetQuorum mid.state ∧ CurrentTargetQuorum third.state then
        { epoch := getCurrentEpoch mid.state, root := nextRoot }
      else { epoch := getCurrentEpoch last.state, root } := by
  have second : (getCurrentEpoch mid.state).toNat = (getCurrentEpoch last.state).toNat + 1 := by
    rw [← midSame]
    exact advanceSlotAcross_epoch_of_lastSlot advanced lastSlot
  have finalEpoch :
      (getCurrentEpoch third.state).toNat = (getCurrentEpoch mid.state).toNat + 1 := by
    rw [← thirdSame]
    exact advanceSlotAcross_epoch_of_lastSlot midStep midSlot
  have toMid := (Run.nil.snoc (Step.slot advanced)).append middle
  have toThird := (Run.nil.snoc (Step.slot midStep)).append tail
  have midAltair := Nat.le_trans altair (fork_le_of_chainSteps toMid.chainSteps)
  have thirdAltair := Nat.le_trans midAltair (fork_le_of_chainSteps toThird.chainSteps)
  have past : 1 < (getCurrentEpoch last.state).toNat := late
  have midLate : 1 < (getCurrentEpoch mid.state).toNat := by omega
  have thirdLate : 1 < (getCurrentEpoch third.state).toNat := by omega
  -- The first step justifies the first checkpoint and the second run keeps it.
  obtain ⟨bit, epoch, read⟩ := advanceSlotAcross_justifiesCurrent altair advanced lastSlot late
    (run.counted_of_included apart altair sameEpoch rootOk included unslashed core) quorum
  rw [rootOk, Except.ok.injEq] at read
  obtain ⟨midKept, midBits⟩ := middle.justification_of_same_epoch midSame.symm
  have firstCheckpoint : mid.state.currentJustifiedCheckpoint =
      { epoch := getCurrentEpoch last.state, root } := by rw [midKept, read, ← epoch]
  have prev : getPreviousEpoch mid.state = getCurrentEpoch last.state := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat, second]
    omega
  -- Even a fresh justification of the first epoch must use its original root.
  have firstRoot := toMid.keeps_recent_root window second.le rootOk
  obtain ⟨old, shifted, newest⟩ := middle_step midStep midSlot midLate midAltair window
    (by rw [prev, firstCheckpoint]; exact firstRoot) nextRootOk (by rw [midBits]; exact bit)
    (by rw [firstCheckpoint, prev])
  rw [firstCheckpoint] at old newest
  -- At the third step the second votes are previous votes, with the same target root.
  obtain ⟨writes, justified, indices, total, previous, current, -, weighed, targetOk, totalOk,
    balanceOk, test, -, -, -, finalized⟩ := weighing_step thirdStep thirdSlot thirdLate thirdAltair
  have startAltair := Nat.le_trans altair (ChainStep.slot advanced).fork_le
  have counted := ((middle.snoc (.slot midStep)).append tail).counted_previous apart
    startAltair finalEpoch (toThird.keeps_recent_root window finalEpoch.le nextRootOk)
    delayed clean nextCore targetOk
  have passed : 2 * total.toNat ≤ 3 * previous.toNat := by
    have more := stake_mono (w := fun index => balanceAt third.state index.toNat) counted
    obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (justificationBalance_ok totalOk)
    obtain ⟨-, -, balanceEq⟩ := getTotalBalance_ok_iff_stake.mp balanceOk
    rw [totalEq, balanceEq]
    omega
  -- The third run keeps both checkpoints, so the last matching rule determines the result.
  obtain ⟨currentKept, bitsKept⟩ := tail.justification_of_same_epoch thirdSame.symm
  have previousKept := (tail.previousJustified_of_same_epoch thirdSame.symm).trans old
  have currentEq := currentKept.trans newest
  have gap : third.state.previousJustifiedCheckpoint.epoch.toNat + 2 =
      (getCurrentEpoch third.state).toNat := by rw [previousKept, finalEpoch, second]
  have recent :
      third.state.currentJustifiedCheckpoint = third.state.previousJustifiedCheckpoint ∨
      third.state.currentJustifiedCheckpoint.epoch.toNat + 1 =
        (getCurrentEpoch third.state).toNat := by
    rw [currentEq, previousKept]
    split
    · exact .inr finalEpoch.symm
    · exact .inl rfl
  have kept : third.state.justificationBits.bits[1] = true := by rw [bitsKept]; exact shifted
  have result := finalized.trans (last_weighing weighed kept gap recent passed)
  change after.state.finalizedCheckpoint = if 2 * total.toNat ≤ 3 * current.toNat then
    third.state.currentJustifiedCheckpoint else third.state.previousJustifiedCheckpoint at result
  rw [result, currentEq, previousKept]
  by_cases onTime : CurrentTargetQuorum mid.state <;> simp [onTime, test]

/-! ## Finality resumes on one chain

The theorems on runs below count votes in blocks of this chain, and take these premises.

- *Own target*: the votes are for the checkpoint of this chain. The voters may have other heads.
- *Inclusion*: blocks include the votes by the end of the epoch, or of the next one.
- *Stake*: the voters hold two thirds of the stake weighed then, unslashed, and from PQ in the core.

They do not derive these from an honest share of two thirds. -/

/-- Votes in the blocks of a run give a checkpoint two thirds of the stake at the end of the run.

The voters may differ from one checkpoint to the next. -/
def Run.Covers {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (target : Checkpoint) : Prop :=
  ∃ voters : Finset ValidatorIndex,
    -- A block of the run includes a vote of each voter for the checkpoint.
    (∀ v ∈ voters, run.IncludesTargetVote target v) ∧
    -- No voter is slashed at the end of the run.
    (∀ v ∈ voters, (last.state.validators.data[v.toNat]?).map (·.slashed) = some false) ∧
    -- From PQ, each voter is in the core of the epoch of the checkpoint.
    --
    -- The upgrade to Izar leaves the core of the epoch before it empty.
    (.pq ≤ last.fork → ∀ v ∈ voters, v ∈ justificationVoters last.state target.epoch) ∧
    -- They hold two thirds of the stake weighed for the epoch in which the run ends.
    --
    -- From PQ that is the core of that epoch.
    --
    -- A late count uses this total, even if its members differ from those of the target epoch.
    2 * stake (fun index => balanceAt last.state index.toNat)
        (justificationVoters last.state (getCurrentEpoch last.state)).toFinset ≤
      3 * stake (fun index => balanceAt last.state index.toNat) voters

/-- A run stays in one epoch, ends at its last slot, and reads the root of its checkpoint. -/
structure Run.EndsEpoch {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (root : Root) : Prop where
  /-- The run stays in one epoch. -/
  same : getCurrentEpoch first.state = getCurrentEpoch last.state
  /-- It ends at the last slot of the epoch. -/
  lastSlot : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0
  /-- Its chain has the root as the block root of the epoch. -/
  rootOk : getBlockRoot last.state (getCurrentEpoch last.state) = .ok root

/-- Some counted voters for an epoch hold two thirds of the stake weighed for the current one. -/
private def Counts (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  ∃ voters : Finset ValidatorIndex,
    -- Justification reads each of them as a voter for the epoch.
    (∀ indices, justificationTargetIndices state epoch = .ok indices →
      voters ⊆ indices.toFinset) ∧
    -- They hold two thirds of the stake weighed.
    2 * stake (fun index => balanceAt state index.toNat)
        (justificationVoters state (getCurrentEpoch state)).toFinset ≤
      3 * stake (fun index => balanceAt state index.toNat) voters

/-- What the end of an epoch does to the justified checkpoints, the bits and the final one. -/
private theorem epoch_end {x y : ForkedBeaconState preset}
    -- The step ends an epoch.
    (step : advanceSlotAcross config checks x = .ok y)
    -- It is the last slot of the epoch.
    (lastSlot : (x.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- It is past the first two epochs.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch x.state)
    -- The fork has participation flags.
    (altair : .altair ≤ x.fork)
    -- The history holds the roots of two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The state reads two roots.
    {prevRoot curRoot : Root}
    -- The first is of the previous epoch.
    (prevRead : getBlockRoot x.state (getPreviousEpoch x.state) = .ok prevRoot)
    -- The second is of the current one.
    (curRead : getBlockRoot x.state (getCurrentEpoch x.state) = .ok curRoot) :
    -- The current justified checkpoint becomes the previous one.
    y.state.previousJustifiedCheckpoint = x.state.currentJustifiedCheckpoint ∧
    -- The new current one is of one of the two epochs, or the old one.
    (y.state.currentJustifiedCheckpoint = { epoch := getCurrentEpoch x.state, root := curRoot } ∨
      y.state.currentJustifiedCheckpoint =
        { epoch := getPreviousEpoch x.state, root := prevRoot } ∨
      y.state.currentJustifiedCheckpoint = x.state.currentJustifiedCheckpoint) ∧
    -- A count for the current epoch justifies it.
    (Counts x.state (getCurrentEpoch x.state) → y.state.justificationBits.bits[0] = true ∧
      y.state.currentJustifiedCheckpoint =
        { epoch := getCurrentEpoch x.state, root := curRoot }) ∧
    -- A count for the previous epoch sets its bit and justifies one of the two epochs.
    (Counts x.state (getPreviousEpoch x.state) → y.state.justificationBits.bits[1] = true ∧
      (y.state.currentJustifiedCheckpoint =
          { epoch := getCurrentEpoch x.state, root := curRoot } ∨
        y.state.currentJustifiedCheckpoint =
          { epoch := getPreviousEpoch x.state, root := prevRoot })) ∧
    -- Older bits move back by one.
    (x.state.justificationBits.bits[0] = true → y.state.justificationBits.bits[1] = true) ∧
    (x.state.justificationBits.bits[1] = true → y.state.justificationBits.bits[2] = true) ∧
    -- With three epochs justified, one of the two old justified checkpoints is final.
    (x.state.justificationBits.bits[1] = true → x.state.justificationBits.bits[2] = true →
      (x.state.justificationBits.bits[0] = true ∨ Counts x.state (getPreviousEpoch x.state)) →
      (x.state.previousJustifiedCheckpoint.epoch.toNat + 3 = (getCurrentEpoch x.state).toNat ∨
        x.state.previousJustifiedCheckpoint.epoch.toNat + 2 =
          (getCurrentEpoch x.state).toNat) →
      y.state.finalizedCheckpoint = x.state.previousJustifiedCheckpoint ∨
        y.state.finalizedCheckpoint = x.state.currentJustifiedCheckpoint) := by
  obtain ⟨cached, justified, cachedOk, computed, -, prev, curr, bits, final⟩ :=
    advanceSlotAcross_justification_steps step lastSlot
  obtain ⟨writes, rfl⟩ := processSlot_ok cachedOk
  rcases processJustificationAndFinalization_reads computed with ⟨tooEarly, -⟩ | ⟨-, indices,
    voters, total, previous, current, prevOk, currOk, totalOk, previousOk, currentOk, weighed⟩
  · exact absurd tooEarly (UInt64.not_le.mpr late)
  have targets : justificationTargetIndices (writes.apply x.state) =
      justificationTargetIndices x.state := by
    funext epoch
    unfold justificationTargetIndices targetIndices
    simp only [altair, ↓reduceDIte]
    rfl
  rw [targets] at prevOk currOk
  change justificationTargetIndices x.state (getPreviousEpoch x.state) = .ok indices at prevOk
  change justificationTargetIndices x.state (getCurrentEpoch x.state) = .ok voters at currOk
  change (if pq : .pq ≤ x.fork then getTotalCoreBalance x.state pq
    else getTotalActiveBalance x.state) = .ok total at totalOk
  change getTotalBalance x.state indices = .ok previous at previousOk
  change getTotalBalance x.state voters = .ok current at currentOk
  -- A count passes the test on the balance of the targets that justification reads.
  have passes {epoch : Epoch} {listed : List ValidatorIndex} {balance : Gwei}
      (listedOk : justificationTargetIndices x.state epoch = .ok listed)
      (balanceOk : getTotalBalance x.state listed = .ok balance)
      (counts : Counts x.state epoch) : 2 * total.toNat ≤ 3 * balance.toNat := by
    obtain ⟨counted, inside, enough⟩ := counts
    have more := stake_mono (w := fun index => balanceAt x.state index.toNat)
      (inside listed listedOk)
    obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (justificationBalance_ok totalOk)
    obtain ⟨-, -, balanceEq⟩ := getTotalBalance_ok_iff_stake.mp balanceOk
    rw [totalEq, balanceEq]
    omega
  have latePasses := passes prevOk previousOk
  have earlyPasses := passes currOk currentOk
  -- Caching the slot keeps both roots.
  have keep {epoch : Epoch} (near : (getCurrentEpoch x.state).toNat ≤ epoch.toNat + 1) :=
    getBlockRoot_processSlot cachedOk
      (slot_lt_epoch_add_historical_of_le preset.slotsPerEpoch_toNat_pos 1 window near)
  have near : (getCurrentEpoch x.state).toNat ≤ (getPreviousEpoch x.state).toNat + 1 := by
    rw [getPreviousEpoch_toNat]
    omega
  have prevKept := (keep near).trans prevRead
  have currKept := (keep (Nat.le_succ _)).trans curRead
  simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at weighed
  obtain ⟨previousWeight, previousWeightOk, threshold, thresholdOk, first, firstOk, currentWeight,
    currentWeightOk, second, secondOk, a, aOk, b, bOk, c, cOk, d, dOk, rfl⟩ := weighed
  have lateTest := threshold_le_iff thresholdOk previousWeightOk
  have earlyTest := threshold_le_iff thresholdOk currentWeightOk
  -- The two justified checkpoints that the step can write.
  have firstEq : first = if threshold ≤ previousWeight then
      { epoch := getPreviousEpoch x.state, root := prevRoot }
      else x.state.currentJustifiedCheckpoint := by
    rcases justifyCheckpoint_ok firstOk with ⟨test, epoch, root⟩ | ⟨test, same⟩
    · rw [ite_eq_left (by simpa using test)]
      have root := root.symm.trans prevKept
      cases first
      simp only [Except.ok.injEq] at epoch root
      rw [epoch, root]
      rfl
    · rw [ite_eq_right (by simpa using test), same]
  have secondEq : second = if threshold ≤ currentWeight then
      { epoch := getCurrentEpoch x.state, root := curRoot } else first := by
    rcases justifyCheckpoint_ok secondOk with ⟨test, epoch, root⟩ | ⟨test, same⟩
    · rw [ite_eq_left (by simpa using test)]
      have root := root.symm.trans currKept
      cases second
      simp only [Except.ok.injEq] at epoch root
      rw [epoch, root]
      rfl
    · rw [ite_eq_right (by simpa using test), same]
  simp only at prev curr bits final
  rw [prev, curr, bits, final, secondEq, firstEq]
  refine ⟨rfl, ?_, fun counts => ?_, fun counts => ?_, fun bit => ?_, fun bit => ?_,
    fun one two zero gap => ?_⟩
  · split
    · exact .inl rfl
    · split
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  · have test := earlyTest.mpr (earlyPasses counts)
    simp [test]
  · have test := lateTest.mpr (latePasses counts)
    refine ⟨by simp [test], ?_⟩
    rw [ite_eq_left test]
    split
    · exact .inl rfl
    · exact .inr rfl
  · simp [shiftJustificationBits, bit]
  · simp [shiftJustificationBits, bit]
  · -- Bits 1 to 3 are set, so a rule on the old previous checkpoint applies.
    have bitOne : (decide (threshold ≤ previousWeight) ||
        x.state.justificationBits.bits[0]) = true := by
      rcases zero with bit | counts
      · simp [bit]
      · simp [lateTest.mpr (latePasses counts)]
    have fires {source offset : Epoch} {result : Bool}
        (computed : finalizes true source offset (getCurrentEpoch x.state) = .ok result)
        (distance : source.toNat + offset.toNat = (getCurrentEpoch x.state).toNat) :
        result = true := by
      have sumOk : addChecked source offset = .ok (getCurrentEpoch x.state) :=
        addChecked_ok_iff.mpr ⟨by rw [distance]; exact (getCurrentEpoch x.state).toNat_lt,
          distance.symm⟩
      simpa [finalizes, liftArith, sumOk, pure, Except.pure, Except.mapError, liftAccessor,
        bind, Except.bind] using computed.symm
    have old : (a || b) = true := by
      rcases gap with three | two'
      · have : a = true := by
          refine fires (source := x.state.previousJustifiedCheckpoint.epoch) (offset := 3) ?_ three
          change finalizes _ _ 3 (getCurrentEpoch x.state) = _ at aOk
          simpa [shiftJustificationBits, one, two, bitOne] using aOk
        simp [this]
      · have : b = true := by
          refine fires (source := x.state.previousJustifiedCheckpoint.epoch) (offset := 2) ?_ two'
          change finalizes _ _ 2 (getCurrentEpoch x.state) = _ at bOk
          simpa [shiftJustificationBits, one, bitOne] using bOk
        simp [this]
    by_cases newer : (c || d) = true
    · exact .inr (by simp only [newer, ↓reduceIte])
    · exact .inl (by simp only [newer, old, Bool.false_eq_true, ↓reduceIte])

/-- Votes in the blocks of an epoch are counted at its end. -/
private theorem Run.Covers.counts {first last : ForkedBeaconState preset}
    -- A run reaches the end of its epoch.
    {run : Run config checks first last} {root : Root}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork has participation flags.
    (altair : .altair ≤ last.fork) (ends : run.EndsEpoch root)
    -- Votes in its blocks reach two thirds of the stake weighed.
    (covers : run.Covers { epoch := getCurrentEpoch last.state, root }) :
    -- The state counts them.
    Counts last.state (getCurrentEpoch last.state) := by
  obtain ⟨voters, included, unslashed, core, quorum⟩ := covers
  exact ⟨voters, run.counted_of_included apart altair ends.same ends.rootOk included unslashed core,
    quorum⟩

/-- Votes in the blocks of an epoch and of the next one are counted at the end of the next. -/
private theorem Run.Covers.counts_next {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {epoch : Epoch} {root : Root}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run starts at Altair or later.
    (altair : .altair ≤ first.fork)
    -- The votes are for the epoch before.
    (next : (getCurrentEpoch last.state).toNat = epoch.toNat + 1)
    -- The last state reads its root.
    (read : getBlockRoot last.state epoch = .ok root)
    -- Votes in its blocks reach two thirds of the stake weighed.
    (covers : run.Covers { epoch, root }) :
    -- The state counts them.
    Counts last.state epoch := by
  have previous : epoch = getPreviousEpoch last.state := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat, next]
    omega
  obtain ⟨voters, included, unslashed, core, quorum⟩ := covers
  refine ⟨voters, fun indices computed => ?_, quorum⟩
  rw [previous] at computed
  exact run.counted_previous apart altair next read included unslashed core computed

/-- **Finality resumes on one chain in two epochs, when votes arrive on time.**

In each of two epochs, blocks include votes for its own checkpoint.

They carry at least two thirds of the stake weighed at that epoch's end.

Then the first epoch is final when the second one ends. -/
theorem Run.finalized_of_covers {first last nextFirst nextLast after : ForkedBeaconState preset}
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run of the first epoch, at a fork with participation flags.
    (run : Run config checks first last) (altair : .altair ≤ last.fork)
    -- That epoch is past the first two.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last.state)
    -- Its chain has the checkpoint root `root` for that epoch.
    {root : Root} (ends : run.EndsEpoch root)
    -- The run of the next epoch, whose checkpoint root is `nextRoot`.
    (step : advanceSlotAcross config checks last = .ok nextFirst)
    (nextRun : Run config checks nextFirst nextLast) {nextRoot : Root}
    (nextEnds : nextRun.EndsEpoch nextRoot)
    -- In each epoch, included votes reach two thirds of the stake weighed at its end.
    (covers : run.Covers { epoch := getCurrentEpoch last.state, root })
    (nextCovers : nextRun.Covers { epoch := getCurrentEpoch nextLast.state, root := nextRoot })
    -- The next epoch ends.
    (nextStep : advanceSlotAcross config checks nextLast = .ok after) :
    -- The first checkpoint is final.
    after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last.state, root } := by
  obtain ⟨voters, included, unslashed, core, quorum⟩ := covers
  obtain ⟨nextVoters, nextIncluded, nextUnslashed, nextCore, nextQuorum⟩ := nextCovers
  exact run.finalized_of_included apart altair ends.same ends.lastSlot late ends.rootOk included
    unslashed core quorum step nextRun nextEnds.same nextEnds.lastSlot nextEnds.rootOk nextIncluded
    nextUnslashed nextCore nextQuorum nextStep

/-- What a run of the next epoch keeps from the end of the one before. -/
private theorem Run.EndsEpoch.next {first last first' last' : ForkedBeaconState preset}
    -- The history holds the roots of two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- One run ends its epoch.
    {run : Run config checks first last} {root : Root} (ends : run.EndsEpoch root)
    -- Another run ends the next one.
    (step : advanceSlotAcross config checks last = .ok first')
    (run' : Run config checks first' last') {root' : Root} (ends' : run'.EndsEpoch root') :
    -- The epochs follow each other.
    (getCurrentEpoch last'.state).toNat = (getCurrentEpoch last.state).toNat + 1 ∧
    getPreviousEpoch last'.state = getCurrentEpoch last.state ∧
    -- The later state still reads the earlier root.
    getBlockRoot last'.state (getCurrentEpoch last.state) = .ok root ∧
    -- The fork never goes back.
    last.fork ≤ first'.fork ∧ first'.fork ≤ last'.fork ∧
    -- Blocks and slots of one epoch keep what was justified.
    last'.state.currentJustifiedCheckpoint = first'.state.currentJustifiedCheckpoint ∧
    last'.state.justificationBits = first'.state.justificationBits ∧
    last'.state.previousJustifiedCheckpoint = first'.state.previousJustifiedCheckpoint := by
  have next : (getCurrentEpoch last'.state).toNat = (getCurrentEpoch last.state).toNat + 1 := by
    rw [← ends'.same]
    exact advanceSlotAcross_epoch_of_lastSlot step ends.lastSlot
  obtain ⟨kept, bits⟩ := run'.justification_of_same_epoch ends'.same.symm
  refine ⟨next, ?_, ((Run.nil.snoc (.slot step)).append run').keeps_recent_root window next.le
    ends.rootOk, fork_le_of_chainSteps (Run.nil.snoc (.slot step)).chainSteps,
    fork_le_of_chainSteps run'.chainSteps, kept, bits,
    run'.previousJustified_of_same_epoch ends'.same.symm⟩
  apply UInt64.toNat_inj.mp
  rw [getPreviousEpoch_toNat, next]
  omega

/-- **Finality resumes on one chain within four epochs, when votes arrive up to an epoch late.**

For each of three epochs in a row, votes reach two thirds at its end, or at the end of the next.

Then one of the three is final when the fourth epoch ends, whatever was justified before.

The last epoch before Izar needs the count at its own end, as the upgrade empties its core. -/
theorem Run.finalized_of_covers_late
    {first last first₁ last₁ first₂ last₂ first₃ last₃ after : ForkedBeaconState preset}
    -- The history holds the roots of two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run of the first epoch, past the first two epochs of the chain.
    (run : Run config checks first last) (late : GENESIS_EPOCH + 1 < getCurrentEpoch last.state)
    -- The run of the second epoch.
    (step : advanceSlotAcross config checks last = .ok first₁)
    (run₁ : Run config checks first₁ last₁)
    -- The run of the third epoch.
    (step₁ : advanceSlotAcross config checks last₁ = .ok first₂)
    (run₂ : Run config checks first₂ last₂)
    -- The run of the fourth epoch.
    (step₂ : advanceSlotAcross config checks last₂ = .ok first₃)
    (run₃ : Run config checks first₃ last₃)
    -- The chain is at Altair or later, and an upgrade may come at the start of an epoch.
    --
    -- At the upgrade to Izar, the epoch before it can only use its first case below.
    (altair : .altair ≤ first.fork)
    -- The roots are the block roots of the four epochs on this chain.
    {root root₁ root₂ root₃ : Root} (ends : run.EndsEpoch root) (ends₁ : run₁.EndsEpoch root₁)
    (ends₂ : run₂.EndsEpoch root₂) (ends₃ : run₃.EndsEpoch root₃)
    -- The votes for the first epoch reach two thirds at its end, or at the end of the next one.
    (covers : run.Covers { epoch := getCurrentEpoch last.state, root } ∨
      ((run.snoc (.slot step)).append run₁).Covers { epoch := getCurrentEpoch last.state, root })
    -- The same holds for the votes for the second epoch.
    (covers₁ : run₁.Covers { epoch := getCurrentEpoch last₁.state, root := root₁ } ∨
      ((run₁.snoc (.slot step₁)).append run₂).Covers
        { epoch := getCurrentEpoch last₁.state, root := root₁ })
    -- It also holds for the votes for the third epoch.
    (covers₂ : run₂.Covers { epoch := getCurrentEpoch last₂.state, root := root₂ } ∨
      ((run₂.snoc (.slot step₂)).append run₃).Covers
        { epoch := getCurrentEpoch last₂.state, root := root₂ })
    -- The fourth epoch ends.
    (step₃ : advanceSlotAcross config checks last₃ = .ok after) :
    -- The first checkpoint is final, or the second, or the third.
    after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last.state, root } ∨
      after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last₁.state, root := root₁ } ∨
      after.state.finalizedCheckpoint =
        { epoch := getCurrentEpoch last₂.state, root := root₂ } := by
  have past : 1 < (getCurrentEpoch last.state).toNat := late
  -- The four epochs follow each other, and each state still reads the root of the epoch before.
  obtain ⟨epoch₁, prev₁, read₁, join₁, ups₁, kept₁, bits₁, -⟩ := ends.next window step run₁ ends₁
  obtain ⟨epoch₂, prev₂, read₂, join₂, ups₂, kept₂, bits₂, -⟩ := ends₁.next window step₁ run₂ ends₂
  obtain ⟨epoch₃, prev₃, read₃, join₃, ups₃, kept₃, bits₃, old₃⟩ :=
    ends₂.next window step₂ run₃ ends₃
  have late₁ : 1 < (getCurrentEpoch last₁.state).toNat := by omega
  have late₂ : 1 < (getCurrentEpoch last₂.state).toNat := by omega
  have late₃ : 1 < (getCurrentEpoch last₃.state).toNat := by omega
  -- The fork never goes back, so every state is at Altair or later.
  have altair₀ := Nat.le_trans altair (fork_le_of_chainSteps run.chainSteps)
  have altair₁ := Nat.le_trans (Nat.le_trans altair₀ join₁) ups₁
  have altair₂ := Nat.le_trans (Nat.le_trans altair₁ join₂) ups₂
  have altair₃ := Nat.le_trans (Nat.le_trans altair₂ join₃) ups₃
  -- The end of the first epoch matters only when its votes are in its own blocks.
  have start (counts : Counts last.state (getCurrentEpoch last.state)) :
      first₁.state.justificationBits.bits[0] = true ∧
        first₁.state.currentJustifiedCheckpoint =
          { epoch := getCurrentEpoch last.state, root } := by
    obtain ⟨voters, inside, quorum⟩ := counts
    obtain ⟨bit, epoch, read⟩ := advanceSlotAcross_justifiesCurrent altair₀ step ends.lastSlot late
      inside quorum
    rw [ends.rootOk, Except.ok.injEq] at read
    exact ⟨bit, by rw [read, ← epoch]⟩
  -- At the end of the second epoch the first has its bit, and one of the two is justified.
  obtain ⟨-, options₁, early₁, delayed₁, shift₁, -, -⟩ := epoch_end step₁ ends₁.lastSlot late₁
    altair₁ window (by rw [prev₁]; exact read₁) ends₁.rootOk
  rw [prev₁] at options₁ delayed₁
  have after₁ : first₂.state.justificationBits.bits[1] = true ∧
      (first₂.state.currentJustifiedCheckpoint =
          { epoch := getCurrentEpoch last₁.state, root := root₁ } ∨
        first₂.state.currentJustifiedCheckpoint =
          { epoch := getCurrentEpoch last.state, root }) := by
    rcases covers with onTime | next
    · obtain ⟨bit, checkpoint⟩ := start (onTime.counts apart altair₀ ends)
      refine ⟨shift₁ (by rw [bits₁]; exact bit), ?_⟩
      rcases options₁ with one | one | one
      · exact .inl one
      · exact .inr one
      · exact .inr (one.trans (kept₁.trans checkpoint))
    · exact delayed₁ (next.counts_next apart altair epoch₁ read₁)
  -- At the end of the third epoch the first two have their bits.
  obtain ⟨moved₂, options₂, early₂, delayed₂, shift₂, shiftTwo₂, -⟩ := epoch_end step₂
    ends₂.lastSlot late₂ altair₂ window (by rw [prev₂]; exact read₂) ends₂.rootOk
  rw [prev₂] at options₂ delayed₂
  have bitTwo : first₃.state.justificationBits.bits[2] = true :=
    shiftTwo₂ (by rw [bits₂]; exact after₁.1)
  have bitOne : first₃.state.justificationBits.bits[1] = true := by
    rcases covers₁ with onTime | next
    · exact shift₂ (by rw [bits₂]; exact (early₁ (onTime.counts apart altair₁ ends₁)).1)
    · exact (delayed₂ (next.counts_next apart (Nat.le_trans altair₀ join₁) epoch₂ read₂)).1
  -- At the end of the fourth epoch all three have their bits, so a rule applies.
  obtain ⟨-, -, -, -, -, -, final⟩ := epoch_end step₃ ends₃.lastSlot late₃ altair₃ window
    (by rw [prev₃]; exact read₃) ends₃.rootOk
  rw [prev₃] at final
  have zero : last₃.state.justificationBits.bits[0] = true ∨
      Counts last₃.state (getCurrentEpoch last₂.state) := by
    rcases covers₂ with onTime | next
    · exact .inl (by rw [bits₃]; exact (early₂ (onTime.counts apart altair₂ ends₂)).1)
    · exact .inr (next.counts_next apart (Nat.le_trans altair₁ join₂) epoch₃ read₃)
  have oldEq : last₃.state.previousJustifiedCheckpoint =
      first₂.state.currentJustifiedCheckpoint := old₃.trans (moved₂.trans kept₂)
  have result := final (by rw [bits₃]; exact bitOne) (by rw [bits₃]; exact bitTwo) zero (by
    rw [oldEq]
    rcases after₁.2 with one | one <;> rw [one]
    · exact .inr (by simp only; omega)
    · exact .inl (by simp only; omega))
  rw [oldEq, kept₃] at result
  rcases result with one | one <;> rw [one]
  · rcases after₁.2 with two | two
    · exact .inr (.inl two)
    · exact .inl two
  · rcases options₂ with two | two | two
    · exact .inr (.inr two)
    · exact .inr (.inl two)
    · rw [two, kept₂]
      rcases after₁.2 with three | three
      · exact .inr (.inl three)
      · exact .inl three

/-- **The margin that late votes need, when the next epoch weighs another core.**

The votes reach two thirds exactly when the expected stake also pays for the net growth of the core.

It pays for the missing votes too. -/
theorem two_mul_stake_le_iff_margin
    -- Both cores use the effective balances of the state that counts.
    --
    -- No balance is assumed constant from one epoch to the next.
    {weight : ValidatorIndex → ℕ}
    -- `target` is the core that votes, and `next` the core whose stake is weighed.
    --
    -- For a late count they are the cores of the checkpoint's epoch and of the epoch after.
    {target next : Finset ValidatorIndex}
    -- `expected` are the members that should vote, and `voters` those whose votes are in blocks.
    {expected voters : Finset ValidatorIndex} (among : voters ⊆ expected) :
    -- The votes in blocks hold two thirds of the core that is weighed.
    2 * stake weight next ≤ 3 * stake weight voters ↔
      -- The stake that joins counts twice, and a missing vote three times.
      2 * (stake weight target + stake weight (next \ target)) +
          3 * stake weight (expected \ voters) ≤
        -- The stake that leaves gives back twice its weight.
        3 * stake weight expected + 2 * stake weight (target \ next) := by
  have split : stake weight next + stake weight (target \ next) =
      stake weight target + stake weight (next \ target) := by
    have joined := Finset.sum_sdiff (f := weight)
      (Finset.inter_subset_left (s₁ := next) (s₂ := target))
    have left := Finset.sum_sdiff (f := weight)
      (Finset.inter_subset_left (s₁ := target) (s₂ := next))
    rw [Finset.sdiff_inter_self_left] at joined left
    rw [Finset.inter_comm next target] at joined
    unfold stake
    omega
  have missing : stake weight (expected \ voters) + stake weight voters =
      stake weight expected := by
    unfold stake
    exact Finset.sum_sdiff among
  omega

end EthLib.Consensus
