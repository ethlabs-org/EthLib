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

Three times their stake covers three times the computed support plus `margin`. -/
def HonestTargetVotes
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) (margin : ℕ) (u : ValidatorIndex) (n : ℕ) (head : Root) : Prop :=
  ∀ state support target slot epochStart participants,
    ((e.world n).state u).getPulledUpHeadState config head = .ok state →
    ((e.world n).state u).computeHonestFfgSupportForCurrentTarget config head = .ok support →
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
theorem quorum_of_count {u : ValidatorIndex} {n margin : ℕ}
    {head : Root} (count : HonestTargetVotes e margin u n head)
    {state : BeaconState preset fork} {support : Gwei}
    (stateOk : ((e.world n).state u).getPulledUpHeadState config head = .ok state)
    (supportOk : ((e.world n).state u).computeHonestFfgSupportForCurrentTarget config head =
      .ok support) :
    ∃ target slot first participants, ∃ voters : Finset ValidatorIndex,
      ((e.world n).state u).getCurrentTarget config head = .ok target ∧
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      ((e.world n).state u).getCurrentStoreEpoch config = .ok target.epoch ∧
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
      pastFfgParticipants ((e.world n).state u) config head first slot = .ok participants ∧
      ((e.world n).state u).getCheckpointBlock head target.epoch = .ok target.root ∧
      (∀ v ∈ voters, v ∈ J ∧
        v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget e v target (e.world n).time ∨ v ∉ participants)) ∧
      3 * support.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters := by
  have supportRead := supportOk
  simp only [Store.computeHonestFfgSupportForCurrentTarget, bind_ok_iff, mapError_ok_iff]
    at supportRead
  obtain ⟨slot, slotOk, readState, stateRead, total, totalOk, score, scoreOk, first, firstOk,
    ⟨weight, adversarial⟩, pairOk, rest⟩ := supportRead
  have stateEq := Except.ok.inj (stateRead.symm.trans stateOk)
  subst readState
  have targetScore := scoreOk
  unfold Store.getCurrentTargetScore at targetScore
  obtain ⟨target, targetOk, _⟩ := bind_ok_iff.mp targetScore
  obtain ⟨_, _, _, _, _, _, adversary, adversaryOk, _⟩ := rest
  have window : ∃ participants,
      pastFfgParticipants ((e.world n).state u) config head first slot = .ok participants := by
    by_cases pq : .pq ≤ fork
    · by_cases started : first < slot
      · simp only [pq, ↓reduceDIte, started, ↓reduceIte, bind_ok_iff] at pairOk
        obtain ⟨_, _, participants, window, _⟩ := pairOk
        exact ⟨participants, by simpa [pastFfgParticipants, pq, started] using window⟩
      · exact ⟨∅, by simp [pastFfgParticipants, pq, started, pure, Except.pure]⟩
    · simp only [pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at pairOk
      obtain ⟨last, lastOk, _, _, _, rfl⟩ := pairOk
      obtain ⟨_, _, _, _, _, equivocationOk, _⟩ := Store.computeAdversarialWeight_steps adversaryOk
      obtain ⟨participants, participantsOk, _⟩ := bind_ok_iff.mp equivocationOk
      exact ⟨participants, by simpa [pastFfgParticipants, pq, lastOk, bind, Except.bind] using participantsOk⟩
  obtain ⟨participants, participantsOk⟩ := window
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have targetRead := targetOk
  simp only [Store.getCurrentTarget, epochOk, Store.getCheckpointForBlock, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at targetRead
  obtain ⟨_, rfl, root, checkpointOk, rfl⟩ := targetRead
  obtain ⟨voters, members, bound⟩ := count state support
    ⟨computeEpochAtSlot preset slot, root⟩ slot first participants
    stateOk supportOk targetOk slotOk firstOk participantsOk
  exact ⟨_, slot, first, participants, voters, targetOk,
    slotOk, epochOk, firstOk, participantsOk, checkpointOk, members, bound⟩

/-- An accepted no-conflict test names the unrealized target or the honest set of the count.

Honest count is assumed, not established by the Boolean test.

In the numerical branch, three times the voters' stake exceeds total balance plus `margin`. -/
theorem quorum_of_no_conflicting_checkpoint {u : ValidatorIndex} {n margin : ℕ}
    {head : Root} (count : HonestTargetVotes e margin u n head)
    (checked : ((e.world n).state u).willNoConflictingCheckpointBeJustified config head =
      .ok true) :
    ((e.world n).state u).getCurrentTarget config head =
        .ok ((e.world n).state u).unrealizedJustifiedCheckpoint ∨
      ∃ state total target slot first participants, ∃ voters : Finset ValidatorIndex,
        ((e.world n).state u).getPulledUpHeadState config head = .ok state ∧
        (if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state) = .ok total ∧
        ((e.world n).state u).getCurrentTarget config head = .ok target ∧
        ((e.world n).state u).getCurrentSlot config = .ok slot ∧
        ((e.world n).state u).getCurrentStoreEpoch config = .ok target.epoch ∧
        computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
        pastFfgParticipants ((e.world n).state u) config head first slot = .ok participants ∧
        ((e.world n).state u).getCheckpointBlock head target.epoch = .ok target.root ∧
        (∀ v ∈ voters, v ∈ J ∧
          v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset ∧
          (SignsTarget e v target (e.world n).time ∨ v ∉ participants)) ∧
        total.toNat + margin < 3 * stake (fun v => balanceAt state v.toNat) voters := by
  obtain ⟨target, targetOk, _⟩ := bind_ok_iff.mp checked
  rcases (Store.willNoConflictingCheckpointBeJustified_eq_ok_true_iff targetOk).mp checked with
    same | ⟨state, total, support, thrice, stateOk, totalOk, supportOk, productOk, lt⟩
  · exact .inl (same ▸ targetOk)
  · obtain ⟨target', slot, first, participants, voters, targetOk', slotOk, epochOk,
      firstOk, participantsOk, checkpointOk, members, bound⟩ :=
      quorum_of_count count stateOk supportOk
    have productNat := (mulChecked_ok_iff.mp productOk).2
    have less := UInt64.lt_iff_toNat_lt.mp lt
    refine .inr ⟨state, total, target', slot, first, participants, voters,
      stateOk, totalOk, targetOk', slotOk, epochOk, firstOk, participantsOk,
      checkpointOk, members, ?_⟩
    simp only [UInt64.toNat_ofNat] at productNat
    omega

/-- An accepted current-target test names the honest set of the count.

Honest count is assumed, not established by the Boolean test.

Three times the voters' stake is at least twice the total balance plus `margin`.
The total counts the current core at PQ and all active validators before PQ. -/
theorem quorum_of_current_target {u : ValidatorIndex} {n margin : ℕ}
    {head : Root} (count : HonestTargetVotes e margin u n head)
    (justified : ((e.world n).state u).willCurrentTargetBeJustified config head = .ok true) :
    ∃ state total target slot first participants, ∃ voters : Finset ValidatorIndex,
      ((e.world n).state u).getPulledUpHeadState config head = .ok state ∧
      (if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state) = .ok total ∧
      ((e.world n).state u).getCurrentTarget config head = .ok target ∧
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      ((e.world n).state u).getCurrentStoreEpoch config = .ok target.epoch ∧
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first ∧
      pastFfgParticipants ((e.world n).state u) config head first slot = .ok participants ∧
      ((e.world n).state u).getCheckpointBlock head target.epoch = .ok target.root ∧
      (∀ v ∈ voters, v ∈ J ∧
        v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset ∧
        (SignsTarget e v target (e.world n).time ∨ v ∉ participants)) ∧
      2 * total.toNat + margin ≤ 3 * stake (fun v => balanceAt state v.toNat) voters := by
  obtain ⟨state, total, support, _, _, stateOk, totalOk, supportOk, -, -, -⟩ :=
    Store.willCurrentTargetBeJustified_eq_ok_true_iff.mp justified
  have twoThirds := Store.two_mul_le_three_mul_of_willCurrentTargetBeJustified stateOk totalOk
    supportOk justified
  obtain ⟨target, slot, first, participants, voters, targetOk, slotOk, epochOk, firstOk,
    participantsOk, checkpointOk, members, bound⟩ :=
    quorum_of_count count stateOk supportOk
  exact ⟨state, total, target, slot, first, participants, voters, stateOk, totalOk, targetOk,
    slotOk, epochOk, firstOk, participantsOk, checkpointOk, members, by omega⟩

end EthLib.Consensus.Models.Network
