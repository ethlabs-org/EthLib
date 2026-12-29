module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Indicators
public import EthLib.Consensus.Proofs.ForkChoiceNetworkModel
public import EthLib.Consensus.Proofs.Transition.EpochJustification

/-!
# Honest count and an accepted checkpoint test

An assumed honest count supplies a concrete set of voters for the current target.

When the no-conflict test accepts its numerical branch, that set has enough stake.

Three times its stake exceeds the total balance plus the margin.

Honest count remains a hypothesis, as in the aggregate safety argument.

This module does not establish the count from a Byzantine-stake bound or prove LMD support.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Ring PQ `compute_honest_ffg_support_for_current_target` reads no committees at epoch start. -/
def pastFfgParticipants (store : Store preset fork) (config : Config) (head : Root)
    (first slot : Slot) : Except ForkChoiceError (Std.TreeSet ValidatorIndex) := do
  if .pq ≤ fork then
    if first < slot then store.getCommitteesBetweenSlots config head first (slot - 1) else pure ∅
  else store.getCommitteesBetweenSlots config head first (← (subChecked slot 1).mapError .arith)

/-- The assumed honest count for a head, measured in its pulled-up state.

Each counted honest validator is active.

It either signs the target or lies outside the past committee set.

Three times their stake covers three times the computed support plus `margin`.

It is asked only for a support that meets a necessary condition of both tests of the rule. -/
def HonestTargetVotes
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ state total support target slot epochStart participants,
    ((e.world n).state u).getPulledUpHeadState config head = .ok state →
    (if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state) =
      .ok total →
    ((e.world n).state u).computeHonestFfgSupportForCurrentTarget config head = .ok support →
    -- Each test of the rule needs this: `total < 3 * support`, or `2 * total ≤ 3 * support`.
    total.toNat ≤ 3 * support.toNat →
    ((e.world n).state u).getCurrentTarget config head = .ok target →
    ((e.world n).state u).getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
    pastFfgParticipants ((e.world n).state u) config head epochStart slot =
      .ok participants →
    ∃ voters : Finset ValidatorIndex,
      (∀ v ∈ voters, v ∈ J ∧
        v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget e v target (e.world n).time ∨ v ∉ participants)) ∧
      3 * support.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters

/-- Instantiating honest count with successful support reads supplies its concrete voters. -/
theorem quorum_of_count
    -- A validator `u`, an event count `n`, a margin and a head.
    {u : ValidatorIndex} {n margin : ℕ} {head : Root}
    -- The honest count for `head` holds in the store of `u` after `n` events.
    (count : HonestTargetVotes e margin u n head)
    {state : BeaconState preset fork} {total support : Gwei}
    -- The pulled-up state of `head` is computed as `state`.
    (stateOk : ((e.world n).state u).getPulledUpHeadState config head = .ok state)
    -- The honest support for the current target is computed as `support`.
    (supportOk : ((e.world n).state u).computeHonestFfgSupportForCurrentTarget config head =
      .ok support)
    -- The core balance of `state` from PQ, and its total active balance before, is `total`.
    (totalOk : (if pq : .pq ≤ fork then getTotalCoreBalance state pq
      else getTotalActiveBalance state) = .ok total)
    -- The support meets a necessary condition of both tests of the rule.
    (accepted : total.toNat ≤ 3 * support.toNat) :
    -- A target, slots, a set of committee members and a set of voters exist.
    ∃ target slot first participants, ∃ voters : Finset ValidatorIndex,
      -- The current target in the chain of `head` is `target`.
      ((e.world n).state u).getCurrentTarget config head = .ok target ∧
      -- The current slot of the store is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      -- The current epoch of the store is the epoch of `target`.
      ((e.world n).state u).getCurrentStoreEpoch config = .ok target.epoch ∧
      -- The first slot of the epoch of `slot` is `first`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
      -- The members of the committees from `first` to the slot before `slot` are `participants`.
      pastFfgParticipants ((e.world n).state u) config head first slot = .ok participants ∧
      -- The checkpoint block of that epoch in the chain of `head` is the root of `target`.
      ((e.world n).state u).getCheckpointBlock head target.epoch = .ok target.root ∧
      -- Each voter is honest.
      (∀ v ∈ voters, v ∈ J ∧
        -- Justification in the current epoch of `state` counts it.
        v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset ∧
        -- It signs `target` by the current time, or it is in none of those committees.
        (SignsTarget e v target (e.world n).time ∨ v ∉ participants)) ∧
      -- Three times `support` plus the margin is at most three times the stake of the voters.
      3 * support.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters := by
  have supportRead := supportOk
  simp only [Store.computeHonestFfgSupportForCurrentTarget, bind_ok_iff, mapError_ok_iff]
    at supportRead
  obtain ⟨slot, slotOk, readState, stateRead, _, _, score, scoreOk, first, firstOk,
    last, lastOk, weight, weightOk, rest⟩ := supportRead
  have stateEq := Except.ok.inj (stateRead.symm.trans stateOk)
  subst readState
  have targetScore := scoreOk
  unfold Store.getCurrentTargetScore at targetScore
  obtain ⟨target, targetOk, _⟩ := bind_ok_iff.mp targetScore
  obtain ⟨_, _, _, _, _, _, adversary, adversaryOk, _⟩ := rest
  -- The adversarial weight reads the committees from the epoch start to `t - 1`.
  obtain ⟨_, _, _, _, _, equivocationOk, _⟩ := Store.computeAdversarialWeight_steps adversaryOk
  obtain ⟨committees, committeesOk, _⟩ := bind_ok_iff.mp equivocationOk
  have window : ∃ participants,
      pastFfgParticipants ((e.world n).state u) config head first slot = .ok participants := by
    by_cases pq : .pq ≤ fork
    · by_cases started : first < slot
      · have same : last = slot - 1 := UInt64.toNat_inj.mp (by
          rw [(subChecked_ok_iff.mp lastOk).2,
            UInt64.toNat_sub_of_le _ _ (subChecked_ok_iff.mp lastOk).1])
        exact ⟨committees, by simpa [pastFfgParticipants, pq, started, same] using committeesOk⟩
      · exact ⟨∅, by simp [pastFfgParticipants, pq, started, pure, Except.pure]⟩
    · exact ⟨committees, by
        simpa [pastFfgParticipants, pq, lastOk, bind, Except.bind, Except.mapError]
          using committeesOk⟩
  obtain ⟨participants, participantsOk⟩ := window
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have targetRead := targetOk
  simp only [Store.getCurrentTarget, epochOk, Store.getCheckpointForBlock, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at targetRead
  obtain ⟨_, rfl, root, checkpointOk, rfl⟩ := targetRead
  obtain ⟨voters, members, bound⟩ := count state total support
    ⟨computeEpochAtSlot preset slot, root⟩ slot first participants
    stateOk totalOk supportOk accepted targetOk slotOk firstOk participantsOk
  exact ⟨_, slot, first, participants, voters, targetOk,
    slotOk, epochOk, firstOk, participantsOk, checkpointOk, members, bound⟩

theorem quorum_of_no_conflicting_checkpoint
    -- A validator `u`, an event count `n`, a margin and a head.
    {u : ValidatorIndex} {n margin : ℕ} {head : Root}
    -- The honest count for `head` is assumed, since the Boolean test does not establish it.
    (count : HonestTargetVotes e margin u n head)
    -- The no-conflict test for `head` accepts.
    (checked : ((e.world n).state u).willNoConflictingCheckpointBeJustified config head =
      .ok true) :
    -- Either the current target is the unrealized justified checkpoint of the store.
    ((e.world n).state u).getCurrentTarget config head =
        .ok ((e.world n).state u).unrealizedJustifiedCheckpoint ∨
      -- Or a state, a total, a target, slots, committee members and voters exist.
      ∃ state total target slot first participants, ∃ voters : Finset ValidatorIndex,
        -- The pulled-up state of `head` is computed as `state`.
        ((e.world n).state u).getPulledUpHeadState config head = .ok state ∧
        -- The core balance of `state` from PQ, and its total active balance before, is `total`.
        (if pq : .pq ≤ fork then getTotalCoreBalance state pq
          else getTotalActiveBalance state) = .ok total ∧
        -- The current target in the chain of `head` is `target`.
        ((e.world n).state u).getCurrentTarget config head = .ok target ∧
        -- The current slot of the store is `slot`.
        ((e.world n).state u).getCurrentSlot config = .ok slot ∧
        -- The current epoch of the store is the epoch of `target`.
        ((e.world n).state u).getCurrentStoreEpoch config = .ok target.epoch ∧
        -- The first slot of the epoch of `slot` is `first`.
        computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
        -- The members of the committees from `first` to the slot before `slot` are `participants`.
        pastFfgParticipants ((e.world n).state u) config head first slot = .ok participants ∧
        -- The checkpoint block of that epoch in the chain of `head` is the root of `target`.
        ((e.world n).state u).getCheckpointBlock head target.epoch = .ok target.root ∧
        -- Each voter is honest.
        (∀ v ∈ voters, v ∈ J ∧
          -- Justification in the current epoch of `state` counts it.
          v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset ∧
          -- It signs `target` by the current time, or it is in none of those committees.
          (SignsTarget e v target (e.world n).time ∨ v ∉ participants)) ∧
        -- In this branch, the total plus the margin is less than three times the voters' stake.
        total.toNat + margin < 3 * stake (fun v => balanceAt state v.toNat) voters := by
  obtain ⟨target, targetOk, _⟩ := bind_ok_iff.mp checked
  rcases (Store.willNoConflictingCheckpointBeJustified_eq_ok_true_iff targetOk).mp checked with
    same | ⟨state, total, support, thrice, stateOk, totalOk, supportOk, productOk, lt⟩
  · exact .inl (same ▸ targetOk)
  · have productNat := (mulChecked_ok_iff.mp productOk).2
    have less := UInt64.lt_iff_toNat_lt.mp lt
    simp only [UInt64.toNat_ofNat] at productNat
    obtain ⟨target', slot, first, participants, voters, targetOk', slotOk, epochOk,
      firstOk, participantsOk, checkpointOk, members, bound⟩ :=
      quorum_of_count count stateOk supportOk totalOk (by omega)
    refine .inr ⟨state, total, target', slot, first, participants, voters,
      stateOk, totalOk, targetOk', slotOk, epochOk, firstOk, participantsOk,
      checkpointOk, members, ?_⟩
    omega

theorem quorum_of_current_target
    -- A validator `u`, an event count `n`, a margin and a head.
    {u : ValidatorIndex} {n margin : ℕ} {head : Root}
    -- The honest count for `head` is assumed, since the Boolean test does not establish it.
    (count : HonestTargetVotes e margin u n head)
    -- The current-target test for `head` accepts.
    (justified : ((e.world n).state u).willCurrentTargetBeJustified config head = .ok true) :
    -- A state, a total, a target, slots, committee members and voters exist.
    ∃ state total target slot first participants, ∃ voters : Finset ValidatorIndex,
      -- The pulled-up state of `head` is computed as `state`.
      ((e.world n).state u).getPulledUpHeadState config head = .ok state ∧
      -- The core balance of `state` from PQ, and its total active balance before, is `total`.
      (if pq : .pq ≤ fork then getTotalCoreBalance state pq
        else getTotalActiveBalance state) = .ok total ∧
      -- The current target in the chain of `head` is `target`.
      ((e.world n).state u).getCurrentTarget config head = .ok target ∧
      -- The current slot of the store is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      -- The current epoch of the store is the epoch of `target`.
      ((e.world n).state u).getCurrentStoreEpoch config = .ok target.epoch ∧
      -- The first slot of the epoch of `slot` is `first`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
      -- The members of the committees from `first` to the slot before `slot` are `participants`.
      pastFfgParticipants ((e.world n).state u) config head first slot = .ok participants ∧
      -- The checkpoint block of that epoch in the chain of `head` is the root of `target`.
      ((e.world n).state u).getCheckpointBlock head target.epoch = .ok target.root ∧
      -- Each voter is honest.
      (∀ v ∈ voters, v ∈ J ∧
        -- Justification in the current epoch of `state` counts it.
        v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset ∧
        -- It signs `target` by the current time, or it is in none of those committees.
        (SignsTarget e v target (e.world n).time ∨ v ∉ participants)) ∧
      -- Twice the total plus the margin is at most three times the stake of the voters.
      2 * total.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters := by
  obtain ⟨state, total, support, _, _, stateOk, totalOk, supportOk, -, -, -⟩ :=
    Store.willCurrentTargetBeJustified_eq_ok_true_iff.mp justified
  have twoThirds := Store.two_mul_le_three_mul_of_willCurrentTargetBeJustified stateOk totalOk
    supportOk justified
  obtain ⟨target, slot, first, participants, voters, targetOk, slotOk, epochOk, firstOk,
    participantsOk, checkpointOk, members, bound⟩ :=
    quorum_of_count count stateOk supportOk totalOk (by omega)
  exact ⟨state, total, target, slot, first, participants, voters, stateOk, totalOk, targetOk,
    slotOk, epochOk, firstOk, participantsOk, checkpointOk, members, by omega⟩

end EthLib.Consensus.Models.Network
