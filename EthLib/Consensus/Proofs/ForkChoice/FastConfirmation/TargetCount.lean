module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Sets
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetVotes
public import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.TargetScore
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes

/-!
# Proofs: the target count of the rule from the votes of the store

The rule counts the honest votes that the target of the current epoch will get, at the least.

It takes the votes so far for the target, less the adversary.

It adds the honest share of the slots still to come.

This file derives that honest count from a bound on the Byzantine stake.

It also derives the second bound from one on the committees still to come.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store : Store preset fork}

/-- The target score is a sum of balances over the successful latest-target tests. -/
private theorem getCurrentTargetScore_eq_sum
    -- The head, its state, the target and the score.
    {head : Root} {state : BeaconState preset fork} {target : Checkpoint} {score : Gwei}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok state)
    -- The target of the current epoch for the head is `target`.
    (targetOk : store.getCurrentTarget config head = .ok target)
    -- The target score of the head is `score`.
    (scoreOk : store.getCurrentTargetScore config head = .ok score) :
    -- Some list `counted` of validator indices is the result of the filter.
    ∃ counted : List ValidatorIndex,
      -- The filter keeps the unslashed validators active in the current epoch of `state`.
      (justificationVoters state (getCurrentEpoch state)).filterM
        (fun index => return !(← validatorAt state index).slashed) =
          (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) ∧
      -- The score sums the balances of the non-equivocators whose latest vote is for the target.
      score.toNat = (counted.map fun index =>
        match store.latestMessages[index]? with
        | none => 0
        | some message =>
          if index ∈ store.equivocatingIndices then 0
          else if (store.getCheckpointForBlock message.root
            (getLatestMessageEpoch preset message)).toOption = some target
          then balanceAt state index.toNat else 0).sum := by
  simp only [getCurrentTargetScore, targetOk, stateOk, bind_ok_iff] at scoreOk
  obtain ⟨t, tOk, s, sOk, active, activeOk, counted, countedOk, summed⟩ := scoreOk
  cases Except.ok.inj tOk
  cases Except.ok.inj sOk
  -- The checked read returns the plain active indices.
  have listed : active = justificationVoters state (getCurrentEpoch state) := by
    by_cases pq : .pq ≤ fork
    · cases read : getAttestingSet state pq (getCurrentEpoch state) <;>
        simp_all [justificationVoters, Except.mapError, Functor.map, Except.map]
    · simp only [pq, ↓reduceDIte, mapError_ok_iff] at activeOk
      simpa [justificationVoters, pq] using getActiveValidatorIndicesChecked_ok activeOk
  rw [listed] at countedOk
  refine ⟨counted, countedOk, toNat_eq_of_sumGwei summed ?_⟩
  intro index member computed valueOk
  cases latest : store.latestMessages[index]? with
  | none =>
    have zero : computed = 0 := by simpa [latest, pure, Except.pure] using valueOk.symm
    simp [zero]
  | some message =>
    by_cases equivocating : index ∈ store.equivocatingIndices
    · have zero : computed = 0 := by
        simpa [latest, equivocating, pure, Except.pure] using valueOk.symm
      simp [equivocating, zero]
    · simp only [latest, equivocating, ite_false, bind_ok_iff] at valueOk
      obtain ⟨checkpoint, checkpointOk, valueOk⟩ := valueOk
      by_cases same : target = checkpoint
      · subst checkpoint
        simp only [ite_true] at valueOk
        simpa [latest, equivocating, checkpointOk, Except.toOption] using
          toNat_eq_balanceAt_of_effectiveBalance valueOk
      · have zero : computed = 0 := by simpa [same, pure, Except.pure] using valueOk.symm
        simp [equivocating, checkpointOk, Ne.symm same, zero, Except.toOption]

/-- A successful total-balance read makes the target score a finite stake, without duplicates. -/
private theorem getCurrentTargetScore_eq_stake
    -- The head, its state, the target, the score and the total balance.
    {head : Root} {state : BeaconState preset fork} {target : Checkpoint} {score total : Gwei}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok state)
    -- The target of the current epoch for the head is `target`.
    (targetOk : store.getCurrentTarget config head = .ok target)
    -- The core balance of `state` from PQ, and its total active balance before, reads as `total`.
    (totalOk : (if pq : .pq ≤ fork then getTotalCoreBalance state pq
      else getTotalActiveBalance state) = .ok total)
    -- The target score of the head is `score`.
    (scoreOk : store.getCurrentTargetScore config head = .ok score)
    -- From PQ no attesting set of the state repeats a member.
    (unique : AttestingSetsNodup state) :
    -- Some list `counted` of validator indices is the result of the filter.
    ∃ counted : List ValidatorIndex,
      -- The filter keeps the unslashed validators active in the current epoch of `state`.
      (justificationVoters state (getCurrentEpoch state)).filterM
        (fun index => return !(← validatorAt state index).slashed) =
          (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) ∧
      -- The list `counted` has no duplicates.
      counted.Nodup ∧
      -- The score is the stake of the non-equivocators in `counted` that last voted for the target.
      score.toNat = stake (fun v => balanceAt state v.toNat)
        (counted.toFinset.filter fun index => (match store.latestMessages[index]? with
          | none => false
          | some message => decide (index ∉ store.equivocatingIndices ∧
            (store.getCheckpointForBlock message.root
              (getLatestMessageEpoch preset message)).toOption = some target)) = true) := by
  obtain ⟨counted, countedOk, summed⟩ := getCurrentTargetScore_eq_sum stateOk targetOk scoreOk
  have distinct : (justificationVoters state (getCurrentEpoch state)).Nodup := by
    by_cases pq : .pq ≤ fork
    · simp only [pq, ↓reduceDIte, getTotalCoreBalance, bind_ok_iff] at totalOk
      obtain ⟨set, read, -⟩ := totalOk
      have all := (Base.mergeSort_perm _ _).nodup_iff.mp (unique pq _ set read)
      simpa [justificationVoters, pq, read] using (List.nodup_append.mp all).1
    · simp only [pq, ↓reduceDIte, getTotalActiveBalance, bind_ok_iff] at totalOk
      obtain ⟨_, activeOk, -⟩ := totalOk
      have sorted := sorted_of_getActiveValidatorIndicesChecked_ok unique activeOk
      rw [getActiveValidatorIndicesChecked_ok activeOk] at sorted
      simpa [justificationVoters, pq, List.Nodup] using sorted.imp UInt64.ne_of_lt
  have keptDistinct := (sublist_of_filterM_ok countedOk).nodup distinct
  refine ⟨counted, countedOk, keptDistinct, ?_⟩
  rw [stake, Finset.sum_filter, List.sum_toFinset _ keptDistinct, summed]
  congr 1
  apply List.map_congr_left
  intro index _
  cases store.latestMessages[index]? with
  | none => simp
  | some message =>
    by_cases equiv : index ∈ store.equivocatingIndices <;> simp [equiv]

/-- PQ counts only the current core members of the committees before the current slot. -/
def ffgPastMembers (state : BeaconState preset fork) (participants : Std.TreeSet ValidatorIndex) :
    Finset ValidatorIndex :=
  if .pq ≤ fork then participants.toList.toFinset.filter (· ∈ justificationVoters state (getCurrentEpoch state))
  else activeMembers state participants

/-- A successful target-support count is the discounted score plus the remaining honest share. -/
private theorem computeHonestFfgSupportForCurrentTarget_eq
    -- The head, its state, the current slot and the support.
    {head : Root} {state : BeaconState preset fork} {slot : Slot} {support : Gwei}
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok state)
    -- The current slot of the store is `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot)
    -- The current epoch starts at slot `first`.
    {first : Slot}
    (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    -- The honest support for the target of the current epoch is `support`.
    (supportOk : store.computeHonestFfgSupportForCurrentTarget config head = .ok support) :
    -- The count reads five values on the way.
    ∃ total soFar score adversary last,
      -- The core balance of `state` from PQ, and its total active balance before, is `total`.
      (if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state) =
        .ok total ∧
      -- The target score of the head is `score`.
      store.getCurrentTargetScore config head = .ok score ∧
      -- The slot before `slot` is `last`.
      subChecked slot 1 = .ok last ∧
      -- The committees from `first` to `last` weigh `soFar` in `state`.
      store.computeCommitteeWeightBetweenSlots config head state first last = .ok soFar ∧
      -- The adversarial weight of the same slots is `adversary`.
      store.computeAdversarialWeight config head state first last = .ok adversary ∧
      -- The support is the score less `adversary`, plus the honest share of the rest of `total`.
      support.toNat = score.toNat - adversary.toNat +
        (total.toNat - soFar.toNat) / 100 *
          (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) := by
  simp only [computeHonestFfgSupportForCurrentTarget, slotOk, stateOk,
    mapError_ok_iff, bind_ok_iff] at supportOk
  obtain ⟨s, sOk, st, stOk, t, tOk, score, scoreOk, epochStart, firstOk, last, lastOk,
    weight, weightOk, remaining, remainingOk, share, shareOk, future, futureOk,
    adversary, adversaryOk, sumOk⟩ := supportOk
  cases Except.ok.inj sOk
  cases Except.ok.inj stOk
  obtain rfl := Except.ok.inj (startOk.symm.trans firstOk)
  have remainingNat := (subChecked_ok_iff.mp remainingOk).2
  have shareNat := (subChecked_ok_iff.mp shareOk).2
  have futureNat := (mulChecked_ok_iff.mp futureOk).2
  have sumNat := (addChecked_ok_iff.mp sumOk).2
  refine ⟨t, weight, score, adversary, last, tOk, scoreOk, lastOk, weightOk, adversaryOk, ?_⟩
  simpa only [toNat_saturatingSub, futureNat, UInt64.toNat_div, remainingNat, shareNat,
    UInt64.toNat_ofNat] using sumNat

/-- A validator active in the pulled-up state of a head is active in the head state too. -/
theorem mem_getActiveValidatorIndices_of_getPulledUpHeadState {head : Root}
    {headState state : BeaconState preset fork} {epoch : Epoch}
    -- The fork is before PQ, where the registry alone fixes the active validators.
    (before : fork < .pq)
    -- The pulled-up state of the head is `state`.
    (stateOk : store.getPulledUpHeadState config head = .ok state)
    -- The store holds `headState` as the state of the head block.
    (headStateOk : store.blockState head = .ok headState)
    -- The store's current epoch is `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- The store's epoch is at most `MAX_SEED_LOOKAHEAD` epochs after the head state's.
    (near : epoch.toNat ≤ (getCurrentEpoch headState).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    {validator : ValidatorIndex}
    -- The validator is active in `state` at the current epoch of `state`.
    (active : validator ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    -- The validator is active in the head state at that same epoch.
    validator ∈ getActiveValidatorIndices headState (getCurrentEpoch state) := by
  simp only [getPulledUpHeadState, headStateOk, epochOk, bind, Except.bind] at stateOk
  split at stateOk
  · -- The head state is behind: its slots are processed to the start of the store's epoch.
    obtain ⟨first, firstOk, processed⟩ := bind_ok_iff.mp stateOk
    have firstOk := mapError_ok_iff.mp firstOk
    have processed := mapError_ok_iff.mp processed
    -- Those slots keep the activity of each epoch up to the fixed epoch of the head state.
    have kept := runKept_processSlots processed
    have within : getCurrentEpoch state ≤ activityFixedEpoch headState := by
      rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with empty | positive
      · -- With no slot in an epoch, every epoch reads as zero.
        have zero : preset.SLOTS_PER_EPOCH = 0 := UInt64.toNat_inj.mp (by simpa using empty)
        have epochZero : getCurrentEpoch state = 0 := by
          simp [getCurrentEpoch, computeEpochAtSlot, zero]
        rw [epochZero]
        exact UInt64.zero_le
      have stateEpoch : getCurrentEpoch state = epoch := by
        rw [getCurrentEpoch, (processSlots_slot processed).2]
        exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive)
          firstOk
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, stateEpoch]
      have := epoch.toNat_lt
      omega
    rw [← (kept.activeIndices within fun pq => absurd pq (Nat.not_le_of_lt before)).1]
    exact active
  · -- Otherwise the pulled-up state is the head state.
    cases Except.ok.inj stateOk
    exact active

section

variable {head : Root} {headState : BeaconState preset fork}
  {slot epochStart lastSlot epochEnd : Slot} {earlier later : Std.TreeSet ValidatorIndex}
  -- Before PQ the committees are read in the state of the head.
  (before : fork < .pq)
  (headStateOk : store.blockState head = .ok headState) (within : headState.RegistryWithinLimit)
  (committeeRoom : headState.validators.data.size *
    (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
  -- The second read may start at the first slot of its epoch, leaving the first read empty.
  (startOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart)
  (lastOk : subChecked slot 1 = .ok lastSlot)
  (endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat)
  (earlierOk : store.getCommitteesBetweenSlots config head epochStart lastSlot = .ok earlier)
  (laterOk : store.getCommitteesBetweenSlots config head slot epochEnd = .ok later)
include before headStateOk within committeeRoom startOk lastOk endNat earlierOk laterOk

/-- Each active validator belongs to exactly one of two adjacent reads of an entire epoch.

Both reads and the activity test use the head state.

The registry must stay within its limit and the committee products must fit in 64 bits. -/
theorem not_mem_iff_mem_getCommitteesBetweenSlots_of_active {v : ValidatorIndex}
    (active : v ∈ getActiveValidatorIndices headState (computeEpochAtSlot preset slot)) :
    v ∉ earlier ↔ v ∈ later := by
  have lastNat := subChecked_ok_iff.mp lastOk
  simp only [UInt64.toNat_one] at lastNat
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have positive := slotsPerEpoch_pos_of_add_one_eq startOk endNat
  constructor
  · -- Together the reads cover every slot of the epoch.
    exact mem_getCommitteesBetweenSlots_of_not_mem (before := before) positive headStateOk
      earlierOk (by omega) laterOk startNat.le (by rw [Nat.succ_mul]; omega) active
  · -- Distinct slots of one epoch have disjoint committees.
    intro inLater inEarlier
    have endEpoch := computeEpochAtSlot_of_add_one_eq startOk endNat
    have firstEpoch := computeEpochAtSlot_computeStartSlotAtEpoch
      (UInt64.lt_iff_toNat_lt.mpr positive) startOk
    exact not_mem_getCommitteesBetweenSlots_of_mem (before := before) headStateOk within
      committeeRoom earlierOk laterOk (UInt64.lt_iff_toNat_lt.mpr (by omega))
      (endEpoch.trans firstEpoch.symm) inEarlier inLater

variable {state : BeaconState preset fork}
  (stateOk : store.getPulledUpHeadState config head = .ok state)
  (slotOk : store.getCurrentSlot config = .ok slot)
  (stateEpoch : getCurrentEpoch state = computeEpochAtSlot preset slot)
  (near : (computeEpochAtSlot preset slot).toNat ≤
    (getCurrentEpoch headState).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
include stateOk slotOk stateEpoch near

/-- Each validator active in the pulled-up state belongs to exactly one of the two reads.

The pulled-up state must be at the store's epoch.

That epoch must be at most `MAX_SEED_LOOKAHEAD` epochs after the head state's. -/
theorem not_mem_iff_mem_getCommitteesBetweenSlots_of_pulledUp {v : ValidatorIndex}
    (active : v ∈ getActiveValidatorIndices state (getCurrentEpoch state)) :
    v ∉ earlier ↔ v ∈ later := by
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := by
    simp [getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  -- Within the lookahead, the head state has the same active validators at that epoch.
  have headActive :=
    mem_getActiveValidatorIndices_of_getPulledUpHeadState before stateOk headStateOk epochOk near
      active
  rw [stateEpoch] at headActive
  exact not_mem_iff_mem_getCommitteesBetweenSlots_of_active before headStateOk within
    committeeRoom startOk lastOk endNat earlierOk laterOk headActive

variable {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]

/-- The stake bound outside the earlier committees holds exactly when that on the later ones does.

Neither bound is proved: both adapt Assumption 2 of [arXiv 2405.00549v4, §3.2][fcr] to the run.

Limitation: silent when the head state is more than `MAX_SEED_LOOKAHEAD` epochs behind the store.

[fcr]: https://arxiv.org/pdf/2405.00549v4#page=8
-/
theorem remaining_stake_bound_iff_committees_to_come
    -- The total balance that the bounds read, and their margin.
    (total : Gwei) (margin : ℕ) :
    -- The set `active` holds the validators active in the current epoch of the pulled-up state.
    let active := (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset
    -- The set `unslashed` holds the validators of that state that are active and not slashed.
    let unslashed := ((unslashedActiveList state).map (·.1)).toFinset
    -- Each validator weighs its effective balance in that state.
    let weight := fun v : ValidatorIndex => balanceAt state v.toNat
    -- The excess is the part of `total` beyond the stake of the active validators.
    let excess := total.toNat - stake weight active
    -- The honest share is 100 less the Byzantine threshold.
    let share := 100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat
    -- Outside the earlier committees, honest stake covers the share of the rest plus `margin / 3`.
    3 * share * (stake weight {v ∈ active | v ∉ earlier} + excess) + 100 * margin ≤
        300 * stake weight {v ∈ unslashed | v ∉ earlier ∧ v ∈ J} ↔
      -- That holds exactly when the same bound holds over the later committees.
      3 * share * (stake weight {v ∈ active | v ∈ later} + excess) + 100 * margin ≤
        300 * stake weight {v ∈ unslashed | v ∈ later ∧ v ∈ J} := by
  have same : ∀ v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset,
      v ∉ earlier ↔ v ∈ later := fun v member =>
    not_mem_iff_mem_getCommitteesBetweenSlots_of_pulledUp before headStateOk within
      committeeRoom startOk lastOk endNat earlierOk laterOk stateOk slotOk stateEpoch near
      (List.mem_toFinset.mp member)
  -- Each unslashed active index is active, so the honest filters agree too.
  have honest : ∀ v ∈ ((unslashedActiveList state).map (·.1)).toFinset,
      (v ∉ earlier ∧ v ∈ J ↔ v ∈ later ∧ v ∈ J) := fun v listed =>
    and_congr (same v (List.mem_toFinset.mpr
      (mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances
        (List.mem_toFinset.mp listed)))) Iff.rfl
  dsimp only
  rw [Finset.filter_congr same, Finset.filter_congr honest]

end

end Store

namespace Models.Network

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A voter for the target of the current epoch is in the committees that the rule reads.

This is the premise for a head with an old block.

It buys the honest target count for such a head; for any other head the fact is proved.

Limitation: runs where those committees miss a voter for the head's target are not covered.

A rule that read these committees from the pulled-up state of the head would not need it.
-/
def StaleHeadVotersInWindow (last : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
    ∀ (head : ForkChoiceNode) (headBlock : BeaconBlock preset fork)
      (slot first lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex)
      (v : ValidatorIndex) (attestation : Attestation preset fork),
    ((e.world k).state w).getHead config = .ok head →
    ((e.world k).state w).blocks[head.root]? = some headBlock →
    ((e.world k).state w).getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first →
    -- The block of such a head is before the start of the current epoch.
    headBlock.slot < first →
    -- It is also at least two epochs before the current epoch.
    (computeEpochAtSlot preset headBlock.slot).toNat + 1 <
      (computeEpochAtSlot preset slot).toNat →
    subChecked slot 1 = .ok lastSlot →
    -- The rule reads the committees of the current epoch from the state of the head.
    --
    -- That state has not processed the epochs in between.
    ((e.world k).state w).getCommitteesBetweenSlots config head.root first lastSlot = .ok participants →
    ((e.world k).state w).getCurrentTarget config head.root = .ok attestation.data.target →
    ((e.world k).state w).VoteOrigin config v attestation →
    -- An assumption on the run: the committees that this state gives still hold the voter.
    v ∈ participants

/-- **The read of the bound is ok.**

A successful total active balance reads the checked active indices of the current epoch.

`unslashedActiveBalances` reads them too, so that read succeeds too.

Every reader of `TargetCountBounds` takes its balances from here.

So none relies on a failed read. -/
theorem unslashedActiveBalances_ok_of_getTotalActiveBalance {state : BeaconState preset fork}
    {total : Gwei} (totalOk : getTotalActiveBalance state = .ok total) :
    unslashedActiveBalances state = .ok (unslashedActiveList state) := by
  refine unslashedActiveBalances_ok fun pq => ?_
  simp only [getTotalActiveBalance, bind_ok_iff] at totalOk
  obtain ⟨_, activeOk, -⟩ := totalOk
  unfold getActiveValidatorIndicesChecked at activeOk
  simp only [dite_eq_left pq, bind_ok_iff] at activeOk
  obtain ⟨attestingSet, read, -⟩ := activeOk
  exact ⟨attestingSet, read⟩

/-- The Byzantine stake that the count of a call assumes, for the reads of one head at one event.

An assumption on the run: the rule checks neither bound.

It buys the honest target count of a call.
-/
def TargetCountBounds [DecidablePred (· ∈ J)] (margin : ℕ) (u : ValidatorIndex) (n : ℕ)
    (head : Root) : Prop :=
  ∀ (state : BeaconState preset fork) (total soFar : Gwei) (slot epochStart : Slot)
    (participants : Std.TreeSet ValidatorIndex),
    -- The state is the pulled-up state of the head.
    ((e.world n).state u).getPulledUpHeadState config head = .ok state →
    (if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state) = .ok total →
    ((e.world n).state u).getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
    pastFfgParticipants ((e.world n).state u) config head epochStart slot = .ok participants →
    (∃ last, subChecked slot 1 = .ok last ∧
      ((e.world n).state u).computeCommitteeWeightBetweenSlots config head state epochStart last =
        .ok soFar) →
    -- The Byzantine validators hold at most the threshold share of the stake of the active members.
    --
    -- Those members are in the committees of the epoch so far.
    --
    -- This is Assumption 2 of the paper.
    --
    -- A successful target score supplies the unslashed voter list for the second bound.
    --
    -- Limitation: runs whose adversary holds more than the threshold share so far are not covered.
    ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
      (Store.ffgPastMembers state participants) J
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 ∧
    -- The honest validators of the slots still to come hold what the rule counts for them.
    --
    -- They hold a third of the margin on top of it.
    --
    -- Limitation: runs where they hold less than the rule counts are not covered.
    ∀ counted, (justificationVoters state (getCurrentEpoch state)).filterM
        (fun i => return !(← validatorAt state i).slashed) =
          (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) →
      3 * ((total.toNat - soFar.toNat) / 100 *
          (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat)) + margin ≤
        3 * stake (fun v => balanceAt state v.toNat)
          {v ∈ counted.toFinset | v ∉ participants ∧ v ∈ J}

/-- The stake that the count of a call assumes, as one bound over the whole epoch.

A second bound applies when the rule deducts more than the target's votes.

An assumption on the run: the rule does not check it.

It buys the honest target count of a call, and `TargetCountBounds` implies it. -/
def TargetCountJointBounds [DecidablePred (· ∈ J)] (margin : ℕ) (u : ValidatorIndex) (n : ℕ)
    (head : Root) : Prop :=
  ∀ (state : BeaconState preset fork) (total soFar score adversary : Gwei)
    (slot epochStart : Slot) (participants : Std.TreeSet ValidatorIndex),
    -- The state is the pulled-up state of the head.
    ((e.world n).state u).getPulledUpHeadState config head = .ok state →
    (if pq : .pq ≤ fork then getTotalCoreBalance state pq else getTotalActiveBalance state) =
      .ok total →
    ((e.world n).state u).getCurrentSlot config = .ok slot →
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
    pastFfgParticipants ((e.world n).state u) config head epochStart slot = .ok participants →
    -- The committees of the epoch so far weigh `soFar`, and the rule deducts `adversary` for them.
    (∃ last, subChecked slot 1 = .ok last ∧
      ((e.world n).state u).computeCommitteeWeightBetweenSlots config head state epochStart last =
        .ok soFar ∧
      ((e.world n).state u).computeAdversarialWeight config head state epochStart last =
        .ok adversary) →
    -- The votes for the target so far weigh `score`.
    ((e.world n).state u).getCurrentTargetScore config head = .ok score →
    -- The list `counted` holds the unslashed voters.
    ∀ counted, (justificationVoters state (getCurrentEpoch state)).filterM
        (fun i => return !(← validatorAt state i).slashed) =
          (Except.ok counted : Except ForkChoiceError (List ValidatorIndex)) →
      let weight := fun v : ValidatorIndex => balanceAt state v.toNat
      let threshold := config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat
      -- The members of the committees so far, and the honest unslashed voters still to come.
      let past := Store.ffgPastMembers state participants
      let toCome := {v ∈ counted.toFinset | v ∉ participants ∧ v ∈ J}
      -- What the rule counts for the slots still to come.
      let share := (total.toNat - soFar.toNat) / 100 * (100 - threshold)
      -- Take the threshold share of the committees so far, less what dishonest members hold there.
      --
      -- With the honest stake to come it covers the count to come and a third of the margin.
      300 * stake weight {v ∈ past | v ∉ J} + 300 * share + 100 * margin ≤
          3 * (threshold * stake weight past) + 300 * stake weight toCome ∧
        -- Say the rule deducts more than the target's votes.
        --
        -- Then the stake to come covers the count to come and a third of the margin alone.
        --
        -- That is asked only if the count to come meets a necessary condition of both tests.
        (score.toNat < adversary.toNat → total.toNat ≤ 3 * share →
          3 * share + margin ≤ 3 * stake weight toCome)

/-- The two separate bounds give the joint one, at every fork and with no other premise. -/
theorem TargetCountBounds.joint [DecidablePred (· ∈ J)] {margin : ℕ} {u : ValidatorIndex} {n : ℕ}
    {head : Root} (bounds : TargetCountBounds (e := e) margin u n head) :
    TargetCountJointBounds (e := e) margin u n head := by
  intro state total soFar score adversary slot epochStart participants stateOk totalOk slotOk
    startOk participantsOk ⟨last, lastOk, weightOk, _⟩ _ counted countedOk
  obtain ⟨⟨-, past⟩, toCome⟩ := bounds state total soFar slot epochStart participants stateOk
    totalOk slotOk startOk participantsOk ⟨last, lastOk, weightOk⟩
  have toCome := toCome counted countedOk
  dsimp only
  exact ⟨by omega, fun _ _ => toCome⟩

/-- The honest count of the rule from a bound on the weight still to vote.

The rule rounds that weight down to a whole percent before it takes the honest share.

That only lowers its count. -/
private theorem honestCount_le_of_sub_le {total weight : Gwei} {bound held margin : ℕ}
    (share : ℕ) (toVote : total.toNat - weight.toNat ≤ bound)
    (honest : 3 * share * bound + 100 * margin ≤ 300 * held) :
    3 * ((total.toNat - weight.toNat) / 100 * share) + margin ≤ 3 * held := by
  have rounded := (Nat.div_mul_le_self (total.toNat - weight.toNat) 100).trans toVote
  have hundred : 100 * (3 * ((total.toNat - weight.toNat) / 100 * share) + margin) ≤
      100 * (3 * held) := by
    calc 100 * (3 * ((total.toNat - weight.toNat) / 100 * share) + margin)
        = 3 * share * ((total.toNat - weight.toNat) / 100 * 100) + 100 * margin := by ring
      _ ≤ 3 * share * bound + 100 * margin := by gcongr
      _ ≤ 300 * held := honest
      _ = 100 * (3 * held) := by ring
  exact Nat.le_of_mul_le_mul_left hundred (by decide)

/-- Before PQ, each index of the unslashed active list names a validator that is not slashed.

The checked read of the active indices succeeds, so each listed position fits 64 bits. -/
private theorem exists_unslashed_of_mem_unslashedActiveList (before : fork < .pq)
    {state : BeaconState preset fork} {indices : List ValidatorIndex}
    (checked : getActiveValidatorIndicesChecked state (getCurrentEpoch state) = .ok indices)
    {v : ValidatorIndex} (member : v ∈ (unslashedActiveList state).map (·.1)) :
    ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      validator.slashed = false := by
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  simp only [List.mem_map, unslashedActiveList, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at member
  obtain ⟨_, _, ⟨validator, position, inZip, flags, same⟩, rfl⟩ := member
  cases same
  have found : state.validators.data[position]? = some validator := by
    simpa using List.mem_zipIdx_iff_getElem?.mp inZip
  simp only [listActiveAt, notPq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at flags
  have fits : position.toUInt64.toNat = position := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt'
      (lt_of_getActiveValidatorIndicesChecked_ok before checked found flags.1)]
  exact ⟨validator, by rw [fits]; exact found, flags.2⟩

/-- A count's bounds follow from the honest share of the stake outside the committees so far. -/
theorem TargetCountBounds.of_remaining [DecidablePred (· ∈ J)] {margin : ℕ} {u : ValidatorIndex}
    {n : ℕ} {head : Root}
    -- The fork is before PQ, where the rule counts the active validators.
    (before : fork < .pq)
    -- Each read gives both bounds; the second stands in for Assumption 2 on the slots to come.
    (bounds : ∀ (state : BeaconState preset fork) (total soFar : Gwei)
      (slot epochStart lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex),
      -- The state is the pulled-up state of the head, which gives the balances and the actives.
      ((e.world n).state u).getPulledUpHeadState config head = .ok state →
      -- The total active balance of the state is `total`.
      getTotalActiveBalance state = .ok total →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The slot before the current one is `lastSlot`.
      subChecked slot 1 = .ok lastSlot →
      -- The committees of the epoch so far, read from the head, weigh `soFar`.
      ((e.world n).state u).computeCommitteeWeightBetweenSlots config head state epochStart
        lastSlot = .ok soFar →
      -- The members of those committees are `participants`.
      ((e.world n).state u).getCommitteesBetweenSlots config head epochStart lastSlot =
        .ok participants →
      -- The Byzantine validators hold at most the threshold share of the active members so far.
      ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
        (Store.activeMembers state participants) J
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100 ∧
      -- The honest unslashed validators outside the committees so far hold the honest share.
      3 * (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) *
          -- That share is of the active stake outside the committees so far.
          (stake (fun v => balanceAt state v.toNat)
              {v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset |
                v ∉ participants} +
            -- It adds the total's excess over active stake, zero once it is at least an increment.
            (total.toNat - stake (fun v => balanceAt state v.toNat)
              (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)) +
          -- They hold a third of the margin on top of it.
          100 * margin ≤
        -- Only honest unslashed stake counts, so the Byzantine, the slashed and the excess do not.
        300 * stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveList state).map (·.1)).toFinset | v ∉ participants ∧ v ∈ J}) :
    -- The bounds of the count hold for the caller's reads of the head at event `n`.
    TargetCountBounds (e := e) margin u n head := by
  intro state total soFar slot epochStart participants stateOk totalOk slotOk startOk
    participantsOk ⟨lastSlot, lastOk, weightOk⟩
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt before
  -- Before PQ the total is the active balance, and the past committees end at the last slot.
  rw [dite_eq_right notPq] at totalOk
  simp only [pastFfgParticipants, notPq, ↓reduceIte, lastOk, Except.mapError, bind,
    Except.bind] at participantsOk
  obtain ⟨byzantine, honest⟩ := bounds state total soFar slot epochStart lastSlot
    participants stateOk totalOk slotOk startOk lastOk weightOk participantsOk
  refine ⟨by simpa only [Store.ffgPastMembers, notPq, ↓reduceIte] using byzantine,
    fun counted countedOk => ?_⟩
  -- The total reads the active validators with the checked read first.
  obtain ⟨indices, checked, -⟩ := bind_ok_iff.mp totalOk
  -- What the rule counts as still to vote is at most the stake outside, plus the excess.
  refine (honestCount_le_of_sub_le _ (Store.sub_computeCommitteeWeightBetweenSlots_le
    (before := before) total.toNat checked participantsOk weightOk) honest).trans
      (Nat.mul_le_mul_left 3 (stake_mono fun v member => ?_))
  -- Each unslashed active validator is one that the target score lists.
  obtain ⟨listed, outside⟩ := Finset.mem_filter.mp member
  have listed := List.mem_toFinset.mp listed
  obtain ⟨validator, found, unslashed⟩ :=
    exists_unslashed_of_mem_unslashedActiveList before checked listed
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_filterM_ok_of_test countedOk ?_ ?_),
    outside⟩
  · simpa only [justificationVoters, notPq, ↓reduceDIte] using
      mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances listed
  · simp [validatorAt_ok_iff.mpr found, unslashed, bind, Except.bind, pure, Except.pure]

/-- A count's second bound follows from a bound on the honest stake in the committees to come. -/
theorem TargetCountBounds.of_committees_to_come [DecidablePred (· ∈ J)]
    {anchor : Store preset fork} {margin : ℕ} {u : ValidatorIndex} {n : ℕ} {head : Root}
    -- The fork is before PQ, where the committees are read in the state of the head.
    (before : fork < .pq)
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The caller `u` is honest.
    (caller : u ∈ J)
    -- The parameter bounds of the configuration let every committee window read.
    (fit : config.CommitteeWindowsFit preset)
    -- From Gloas, the registries of the held states stay within the limit.
    (registries : .glamsterdam ≤ fork → HeldRegistriesWithinLimit ((e.world n).state u))
    -- An assumption on the run: the head state is not far behind the store.
    (near : ∀ headState epoch, ((e.world n).state u).blockState head = .ok headState →
      ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch →
      -- The store's epoch is at most `MAX_SEED_LOOKAHEAD` epochs after the head state's.
      epoch.toNat ≤ (getCurrentEpoch headState).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The latest slot of a 64-bit time, plus an epoch, fits in 64 bits.
    (slots : (2 ^ 64 - 1) / config.SLOT_DURATION_MS.toNat + preset.SLOTS_PER_EPOCH.toNat <
      2 ^ 64)
    -- The first bound of the count, on the committees so far, is a premise.
    (soFar : ∀ (state : BeaconState preset fork) (total weight : Gwei)
      (slot epochStart lastSlot : Slot) (participants : Std.TreeSet ValidatorIndex),
      -- The state is the pulled-up state of the head, which gives the balances and the actives.
      ((e.world n).state u).getPulledUpHeadState config head = .ok state →
      -- The total active balance of the state is `total`.
      getTotalActiveBalance state = .ok total →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The slot before the current one is `lastSlot`.
      subChecked slot 1 = .ok lastSlot →
      -- The committees of the epoch so far, read from the head, weigh `weight`.
      ((e.world n).state u).computeCommitteeWeightBetweenSlots config head state epochStart
        lastSlot = .ok weight →
      -- The members of those committees are `participants`.
      ((e.world n).state u).getCommitteesBetweenSlots config head epochStart lastSlot =
        .ok participants →
      -- The Byzantine validators hold at most the threshold share of the active members so far.
      ByzantineStakeAtMost (fun v => balanceAt state v.toNat)
        (Store.activeMembers state participants) J
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100)
    -- Assume a bound on the head's committees to come; past the least lookahead others may attest.
    (toCome : ∀ (state : BeaconState preset fork) (total : Gwei)
      (slot epochStart epochEnd : Slot) (later : Std.TreeSet ValidatorIndex),
      -- The state is the pulled-up state of the head, which gives the balances and the actives.
      ((e.world n).state u).getPulledUpHeadState config head = .ok state →
      -- The total active balance of the state is `total`.
      getTotalActiveBalance state = .ok total →
      -- The store's current slot is `slot`.
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      -- The epoch of that slot starts at `epochStart`.
      computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok epochStart →
      -- The current epoch ends at slot `epochEnd`.
      epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat →
      -- The members of the head's committees from the current slot to `epochEnd` are `later`.
      ((e.world n).state u).getCommitteesBetweenSlots config head slot epochEnd = .ok later →
      -- The honest unslashed members of the committees still to come hold the honest share.
      3 * (100 - config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat) *
          -- That share is of the active stake in those committees.
          (stake (fun v => balanceAt state v.toNat)
              {v ∈ (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset |
                v ∈ later} +
            -- It adds the total's excess over the active stake.
            (total.toNat - stake (fun v => balanceAt state v.toNat)
              (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset)) +
          -- They hold a third of the margin on top of it.
          100 * margin ≤
        -- Only honest unslashed stake in those committees counts.
        300 * stake (fun v => balanceAt state v.toNat)
          {v ∈ ((unslashedActiveList state).map (·.1)).toFinset | v ∈ later ∧ v ∈ J}) :
    -- The bounds of the count hold for the caller's reads of the head at event `n`.
    TargetCountBounds (e := e) margin u n head := by
  have forward := e.forwardReachable
    (fun w member => (start w member) ▸ Store.ForwardReachable.anchor anchored) n u caller
  have positive := fit.positive
  apply TargetCountBounds.of_remaining before
  intro state total weight slot epochStart lastSlot participants stateOk totalOk slotOk startOk
    lastOk weightOk participantsOk
  refine ⟨soFar state total weight slot epochStart lastSlot participants stateOk totalOk slotOk
    startOk lastOk weightOk participantsOk, ?_⟩
  have parsed := stateOk
  simp only [Store.getPulledUpHeadState, bind_ok_iff] at parsed
  obtain ⟨headState, headStateOk, -⟩ := parsed
  have epochOk : ((e.world n).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have stateEpoch := forward.pulledUpHeadState_epoch positive epochOk stateOk
  have slotNat := computeStartSlotAtEpoch_le_lt (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  -- The epoch starts no later than the current slot, so the next epoch starts below `2^64`.
  have roomNat := slot_add_window_lt_of_le_slotAtTime (mapError_ok_iff.mp slotOk) slotNat.1 slots
  -- The last slot of the epoch.
  let epochEnd : Slot := UInt64.ofNat (epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat - 1)
  have endNat : epochEnd.toNat + 1 = epochStart.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    simp only [epochEnd, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have endEpoch := computeEpochAtSlot_of_add_one_eq startOk endNat
  -- The head state's registry is within the limit: by its type before Gloas, held from Gloas.
  have within : headState.RegistryWithinLimit := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact registries gloas _ _ (Store.blockState_ok_iff.mp headStateOk)
    · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) headState
  have committeeRoom : headState.validators.data.size *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ within)) fit.committees
  -- The committees still to come read, up to the end of the epoch.
  obtain ⟨later, laterOk⟩ := Store.getCommitteesBetweenSlots_exists_of_epoch_le
    (first := slot) (last := epochEnd) (before := before) fit headStateOk within slotOk
    (by omega) (by rw [endEpoch])
  -- The bound on the later committees is the bound outside the earlier ones for these reads.
  exact (Store.remaining_stake_bound_iff_committees_to_come (J := J) before headStateOk
    within committeeRoom startOk lastOk endNat participantsOk laterOk stateOk slotOk stateEpoch
    (near headState _ headStateOk epochOk) total margin).mpr
      (toCome state total slot epochStart epochEnd later stateOk totalOk slotOk startOk endNat
        laterOk)

/-- A latest vote's checkpoint target has been signed by the event that holds the vote. -/
private theorem Execution.exists_attestation_of_latestMessages
    -- The anchor store.
    {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The validator `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J)
    -- An event, a validator and a vote.
    {n : ℕ} {v : ValidatorIndex} {message : LatestMessage fork}
    -- At event `n`, the store of `u` holds `message` as the latest vote of `v`.
    (found : ((e.world n).state u).latestMessages[v]? = some message)
    -- A checkpoint.
    {target : Checkpoint}
    -- The checkpoint of the vote's block at the vote's epoch is `target`, in the store of `u`.
    (targetOk : ((e.world n).state u).getCheckpointForBlock message.root
      (getLatestMessageEpoch preset message) = .ok target) :
    -- Some attestation has the target `target`.
    ∃ attestation : Attestation preset fork, attestation.data.target = target ∧
      -- It is the origin of the vote of `v` in the store of `u`.
      ((e.world n).state u).VoteOrigin config v attestation ∧
      -- The validator `v` signed a vote with that target by the time of event `n`.
      SignsTarget e v target (e.world n).time := by
  obtain ⟨attestation, m, seen, same, signed, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start caller found
  have epoch : getLatestMessageEpoch preset message = attestation.data.target.epoch := by
    rw [same]
    unfold getLatestMessageEpoch LatestMessage.ofAttestation
    split
    · exact origin.targetEpoch.symm
    · rfl
  have root : message.root = attestation.data.beaconBlockRoot := by rw [same]; rfl
  rw [epoch, root] at targetOk
  have targetEq : attestation.data.target = target := by
    simpa [Store.getCheckpointForBlock, origin.targetRoot] using targetOk
  exact ⟨attestation, targetEq, origin,
    n, le_rfl, m, e.view_subset_sent n u seen, attestation.data, signed, targetEq⟩

/-- A voter for the target of the head is in the committees that the rule reads. -/
private theorem Execution.mem_window_of_target {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Before PQ the rule reads the head state's committees; `mem_window_of_target_pq` covers PQ.
    (early : fork < .pq)
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The head state must be before the mix that the seed of the epoch reads is written again.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {w : ValidatorIndex}
    -- The validator `w` is honest.
    (honest : w ∈ J) {k : ℕ} {head : ForkChoiceNode}
    {slot first lastSlot : Slot} {participants : Std.TreeSet ValidatorIndex}
    {v : ValidatorIndex} {attestation : Attestation preset fork}
    -- At event `k`, the current slot of the store of `w` is `slot`.
    (slotOk : ((e.world k).state w).getCurrentSlot config = .ok slot)
    -- The current epoch starts at slot `first`.
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    -- The slot before `slot` is `lastSlot`.
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The rule reads the committees of the current epoch so far, in the state of the head.
    (windowOk : ((e.world k).state w).getCommitteesBetweenSlots config head.root first lastSlot =
      .ok participants)
    -- The target is the one of the current epoch, in the chain of the head.
    (targetOk : ((e.world k).state w).getCurrentTarget config head.root =
      .ok attestation.data.target)
    -- The attestation is the origin of a vote of `v` in the store of `w`.
    (origin : ((e.world k).state w).VoteOrigin config v attestation)
    -- One of two cases holds, in each of which the target and head states agree on the committees.
    (inReach : (∀ rootBlock : BeaconBlock preset fork,
      -- In the first case, the store holds `rootBlock` at the target root.
      ((e.world k).state w).blocks[attestation.data.target.root]? = some rootBlock →
      -- Its epoch is at most one before the current one, so the vote and the head descend from it.
      (computeEpochAtSlot preset slot).toNat ≤
        (computeEpochAtSlot preset rootBlock.slot).toNat + 1) ∨
      -- Or the block of the head is in the current epoch.
      ∀ headBlock : BeaconBlock preset fork,
        -- The held head block's slot is at or after `first`, so the target state runs on to it.
        ((e.world k).state w).blocks[head.root]? = some headBlock → first ≤ headBlock.slot) :
    -- The voter is in those committees.
    v ∈ participants := by
  have reached := e.forwardReachableWith
    (fun u member => (start u member) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  -- The target is the current one, so its epoch is the epoch of the slot.
  obtain ⟨epoch, targetRoot, -, headTarget, targetEq⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have epochRead : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have targetEpoch := Store.epoch_eq_of_getCurrentTarget epochRead targetOk
  have rootEq : attestation.data.target.root = targetRoot := congrArg Checkpoint.root targetEq
  obtain ⟨_, rootBlock, _, rootFound, _, headDescends⟩ :=
    Store.isAncestor_of_getCheckpointBlock headTarget
  have voteTarget := origin.targetRoot
  rw [rootEq] at voteTarget
  obtain ⟨_, _, _, _, _, voteDescends⟩ := Store.isAncestor_of_getCheckpointBlock voteTarget
  rw [← rootEq] at rootFound headDescends voteDescends
  -- The head has a state, at or before the current slot.
  obtain ⟨headBlock, headBlockFound, -⟩ := Store.slot_le_of_isAncestor rootFound headDescends
  obtain ⟨headState, headFound, -, -⟩ := reached.reachable.blockStatesFromParents headBlockFound
  have headLe := reached.forwardReachable.slot_le_of_blockState_of_getCurrentSlot headFound slotOk
  have headCurrent :
      (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset slot).toNat := by
    rw [getCurrentEpoch_toNat]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp headLe)
  have voteEpoch :
      computeEpochAtSlot preset attestation.data.slot = computeEpochAtSlot preset slot :=
    origin.targetEpoch.symm.trans targetEpoch
  -- The target state and the state of the head agree on the committees of the vote.
  obtain ⟨targetState, index, committee, targetFound, below, committeeOk, member⟩ :=
    origin.exists_mem_committee
  have agree : CommitteesKept (computeEpochAtSlot preset attestation.data.slot) targetState
        headState ∧
      getCommitteeCountPerSlot headState (computeEpochAtSlot preset attestation.data.slot) =
        getCommitteeCountPerSlot targetState (computeEpochAtSlot preset attestation.data.slot) := by
    rcases inReach with near | atOrAfter
    · exact reached.committeesKept_of_voteOrigin anchorSlot minLookahead maxLookahead (by omega)
        rootFound headDescends origin rfl voteDescends
        (by rw [voteEpoch]; exact near rootBlock rootFound) targetFound headFound
        (by rw [voteEpoch]; omega)
        (fun pq => absurd pq (Nat.not_le_of_lt early))
    · -- The state of the target checkpoint runs on to the state of the head.
      have startOk : computeStartSlotAtEpoch preset attestation.data.target.epoch = .ok first := by
        rw [targetEpoch]
        exact firstOk
      have checkpoint : ((e.world k).state w).getCheckpointBlock head.root
          attestation.data.target.epoch = .ok attestation.data.target.root := by
        rw [targetEq]
        exact headTarget
      have run := reached.runKept_of_checkpointState anchorSlot checkpoint headBlockFound startOk
        (atOrAfter headBlock headBlockFound) targetFound headFound
      -- The target state is in the epoch of the vote or a later one.
      have targetEpochLe := reached.epoch_le_of_checkpointState targetFound origin.targetEpoch
      exact run.committees_count (by omega) (le_activityFixedEpoch maxLookahead (by omega))
        (by rw [voteEpoch]; omega) fun pq =>
          absurd pq (Nat.not_le_of_lt early)
  obtain ⟨kept, count⟩ := agree
  -- The slot of the vote is in the range that the rule reads.
  have low : first ≤ attestation.data.slot := by
    have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have divLe := Nat.div_mul_le_self attestation.data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    change (computeEpochAtSlot preset attestation.data.slot).toNat *
      preset.SLOTS_PER_EPOCH.toNat ≤ attestation.data.slot.toNat at divLe
    rw [voteEpoch] at divLe
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have high : attestation.data.slot ≤ lastSlot := by
    obtain ⟨current, currentOk, past⟩ := origin.past
    have currentEq := Except.ok.inj (currentOk.symm.trans slotOk)
    subst current
    have lastNat := (subChecked_ok_iff.mp lastOk).2
    have pastNat := UInt64.lt_iff_toNat_lt.mp past
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_one] at lastNat
    omega
  exact Store.mem_getCommitteesBetweenSlots early windowOk low high
    (Store.blockState_ok_iff.mpr headFound) (count ▸ below)
    ((kept _ _ rfl).trans committeeOk) member

/-- Take any head and a voter for the target of the head.

From PQ the voter is in the committees that the rule reads.

The rule reads the committees of each slot in its shuffling source.

That source agrees with the target state of the vote on the committees of the epoch.

`committeesKept_of_slotShufflingSource` gives that agreement.

The store must run the real signature checks (`SignatureChecks.bls`), as the rule does.
-/
private theorem Execution.mem_window_of_target_pq {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (pq : .pq ≤ fork) (real : checks = .bls) (window : RingWindow preset)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {w : ValidatorIndex} (honest : w ∈ J) {k : ℕ} {head : ForkChoiceNode}
    {slot first lastSlot : Slot} {participants : Std.TreeSet ValidatorIndex}
    {v : ValidatorIndex} {attestation : Attestation preset fork}
    (slotOk : ((e.world k).state w).getCurrentSlot config = .ok slot)
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    (lastOk : subChecked slot 1 = .ok lastSlot)
    (windowOk : ((e.world k).state w).getCommitteesBetweenSlots config head.root first lastSlot =
      .ok participants)
    (targetOk : ((e.world k).state w).getCurrentTarget config head.root =
      .ok attestation.data.target)
    (origin : ((e.world k).state w).VoteOrigin config v attestation) :
    v ∈ participants := by
  subst real
  have reached := e.forwardReachableWith
    (fun u member => (start u member) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  -- The target is the head's checkpoint at the epoch of the slot, which is the vote's epoch.
  obtain ⟨epoch, targetRoot, -, headTarget, targetEq⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have epochRead : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have targetEpoch := Store.epoch_eq_of_getCurrentTarget epochRead targetOk
  have voteEpoch :
      computeEpochAtSlot preset attestation.data.slot = computeEpochAtSlot preset slot :=
    origin.targetEpoch.symm.trans targetEpoch
  have checkpoint : ((e.world k).state w).getCheckpointBlock head.root
      attestation.data.target.epoch = .ok attestation.data.target.root := by
    rw [targetEq]
    exact headTarget
  -- The slot of the vote is in the range that the rule reads.
  have low : first ≤ attestation.data.slot := by
    have firstNat := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have divLe := Nat.div_mul_le_self attestation.data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    change (computeEpochAtSlot preset attestation.data.slot).toNat *
      preset.SLOTS_PER_EPOCH.toNat ≤ attestation.data.slot.toNat at divLe
    rw [voteEpoch] at divLe
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  have high : attestation.data.slot ≤ lastSlot := by
    obtain ⟨current, currentOk, past⟩ := origin.past
    have currentEq := Except.ok.inj (currentOk.symm.trans slotOk)
    subst current
    have lastNat := (subChecked_ok_iff.mp lastOk).2
    have pastNat := UInt64.lt_iff_toNat_lt.mp past
    rw [UInt64.le_iff_toNat_le]
    simp only [UInt64.toNat_one] at lastNat
    omega
  -- The rule reads the slot of the vote in its shuffling source.
  --
  -- That source keeps the target state's committees of the epoch.
  obtain ⟨members, membersOk⟩ :=
    Store.getSlotCommittee_ok_of_getCommitteesBetweenSlots windowOk low high
  obtain ⟨shuffled, sourceOk, -⟩ :=
    Store.exists_slotShufflingSource_of_getSlotCommittee pq membersOk
  obtain ⟨targetState, index, committee, targetFound, below, committeeOk, member⟩ :=
    origin.exists_mem_committee
  obtain ⟨kept, count⟩ := reached.committeesKept_of_slotShufflingSource anchorSlot window
    maxLookahead ring checkpoint origin.targetEpoch.symm targetFound sourceOk
  rw [origin.targetEpoch] at kept count
  exact Store.mem_getCommitteesBetweenSlots_of_pq pq windowOk low high sourceOk (count ▸ below)
    ((kept _ _ rfl).trans committeeOk) member

/-- A voter for the target of the head is in the committees that the rule reads. -/
private theorem Execution.mem_window_of_target_or_stale
    -- The anchor store.
    {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- From PQ the store runs the real signature checks (`SignatureChecks.bls`).
    --
    -- From PQ the preset has the ring window.
    (pqInputs : .pq ≤ fork → checks = .bls ∧ RingWindow preset)
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Before PQ, a head two or more epochs old has each voter for its target in its committees.
    {limit : ℕ} (stale : fork < .pq → StaleHeadVotersInWindow (e := e) limit)
    {w : ValidatorIndex}
    -- The validator `w` is honest.
    (honest : w ∈ J) {k : ℕ}
    -- Event `k` is at time `limit` or before.
    (bounded : (e.world k).time ≤ limit)
    -- A head, slots, the members of committees, a voter and its attestation.
    {head : ForkChoiceNode} {slot first lastSlot : Slot}
    {participants : Std.TreeSet ValidatorIndex} {v : ValidatorIndex}
    {attestation : Attestation preset fork}
    -- At event `k`, the store of `w` has the head `head`.
    (headOk : ((e.world k).state w).getHead config = .ok head)
    -- Its current slot is `slot`.
    (slotOk : ((e.world k).state w).getCurrentSlot config = .ok slot)
    -- The current epoch starts at slot `first`.
    (firstOk : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok first)
    -- The slot before `slot` is `lastSlot`.
    (lastOk : subChecked slot 1 = .ok lastSlot)
    -- The rule reads the committees of the current epoch so far, in the state of the head.
    (windowOk : ((e.world k).state w).getCommitteesBetweenSlots config head.root first lastSlot =
      .ok participants)
    -- The target of the attestation is the one of the current epoch, in the chain of the head.
    (targetOk : ((e.world k).state w).getCurrentTarget config head.root =
      .ok attestation.data.target)
    -- The attestation is the origin of a vote of `v` in the store of `w`.
    (origin : ((e.world k).state w).VoteOrigin config v attestation) :
    -- The voter is in those committees.
    v ∈ participants := by
  by_cases pq : .pq ≤ fork
  · obtain ⟨real, window⟩ := pqInputs pq
    exact Execution.mem_window_of_target_pq anchored start anchorSlot pq real window maxLookahead
      ring honest slotOk firstOk lastOk windowOk targetOk origin
  have early := Nat.lt_of_not_le pq
  -- For a head with a block in the current epoch, the membership is proved.
  by_cases atOrAfter : ∀ headBlock : BeaconBlock preset fork,
      ((e.world k).state w).blocks[head.root]? = some headBlock → first ≤ headBlock.slot
  · exact Execution.mem_window_of_target anchored start anchorSlot early minLookahead
      maxLookahead ring honest slotOk firstOk lastOk windowOk targetOk origin (.inr atOrAfter)
  -- The block of the head is before the start of the epoch, so it is the block of the target.
  obtain ⟨headBlock, headFound, below⟩ : ∃ headBlock : BeaconBlock preset fork,
      ((e.world k).state w).blocks[head.root]? = some headBlock ∧ headBlock.slot < first := by
    simp only [not_forall] at atOrAfter
    obtain ⟨headBlock, found, not_le⟩ := atOrAfter
    exact ⟨headBlock, found, UInt64.not_le.mp not_le⟩
  obtain ⟨epoch, targetRoot, epochOk, headTarget, targetEq⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have epochEq : epoch = computeEpochAtSlot preset slot :=
    Store.getCurrentStoreEpoch_eq slotOk epochOk
  have rootIsHead : attestation.data.target.root = head.root := by
    rw [targetEq]
    simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at headTarget
    obtain ⟨boundary, boundaryOk, ancestor, walk, rooted⟩ := headTarget
    rw [epochEq, firstOk, Except.ok.injEq] at boundaryOk
    subst boundaryOk
    rw [Store.getAncestor_of_le (node := ⟨head.root, .pending⟩) headFound (UInt64.le_of_lt below),
      Except.ok.injEq] at walk
    subst walk
    exact rooted.symm
  -- For a head with a block at most one epoch back, the membership is proved too.
  by_cases near : (computeEpochAtSlot preset slot).toNat ≤
      (computeEpochAtSlot preset headBlock.slot).toNat + 1
  · refine Execution.mem_window_of_target anchored start anchorSlot early minLookahead
      maxLookahead ring honest slotOk firstOk lastOk windowOk targetOk origin (.inl ?_)
    intro rootBlock found
    rw [rootIsHead, headFound, Option.some.injEq] at found
    subst found
    exact near
  -- A head two or more epochs back is stale, and the premise on stale heads gives the membership.
  · exact stale early w honest k bounded head headBlock slot first lastSlot participants v attestation
      headOk headFound slotOk firstOk below (by omega) lastOk windowOk targetOk origin

/-- Honest validators hold the count that the rule makes for the target, with a margin.

The count follows from the joint bound on the stake of the epoch.

From Izar the aligned balances also need `params`, the alignment of Izar's maximum balance.

The theorem covers `.pq`, so the other premises do not imply `params`.

At `.pq`, take an increment of 3 ETH, earlier maximums of 33, 33 and 2,049 ETH, and 8,192 for Izar.

Then `maxAligned` holds, but 8,192 ETH is not a whole number of increments.

Mainnet and minimal prove `params`: `izarAlignment_mainnet` and `izarAlignment_minimal`. -/
theorem Execution.honestTargetVotes_of_jointBounds [DecidablePred (· ∈ J)]
    {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state keeps the invariant, which with aligned maxima aligns the head's balances.
    --
    -- From Izar the third asks that the increment be below `2^48` and divide Izar's maximum.
    --
    -- It is empty before Izar.
    (sound : Invariant anchorState)
    -- The preset's maximum balances are aligned, a preset fact proved for mainnet and minimal.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (params : IzarAlignment preset fork)
    -- A slot lasts at least one millisecond.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- From PQ the store runs the real signature checks (`SignatureChecks.bls`), as the rule does.
    --
    -- From PQ the preset has the ring window.
    --
    -- The anchor's attesting sets are well formed.
    --
    -- The seed's lookahead holds one more epoch than its minimum.
    --
    -- So every pulled-up state's attesting sets are well formed too.
    (pqInputs : .pq ≤ fork → checks = .bls ∧ RingWindow preset ∧
      AttestingSetsWellFormed anchorState ∧
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The minimum seed lookahead is at least one epoch.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The maximum seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Before PQ, heads whose block is at least two epochs back get the stale-head premise.
    {limit : ℕ} (stale : fork < .pq → StaleHeadVotersInWindow (e := e) limit)
    -- The effective balance increment is a multiple of 100.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    {margin : ℕ} {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- Event `n` is at time `limit` or before.
    (bounded : (e.world n).time ≤ limit)
    {head : Root}
    -- At event `n`, the store of `u` has a head whose root is `head`.
    (headOk : ∃ node, ((e.world n).state u).getHead config = .ok node ∧ node.root = head)
    -- The joint bound of the count holds.
    (bounds : TargetCountJointBounds (e := e) margin u n head) :
    -- Three times the honest voters' stake covers three times the rule's count, plus the margin.
    HonestTargetVotes e margin u n head := by
  classical
  intro state total support target slot epochStart participants stateOk totalOk supportOk accepted
    targetOk slotOk startOk windowOk
  obtain ⟨node, headRead, rfl⟩ := headOk
  have forward := e.forwardReachableWith
    (fun w honest => (start w honest) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have sameEpoch := forward.getCurrentEpoch_getPulledUpHeadState slotOk stateOk
  obtain ⟨total', soFar, score, adversary, last, totalOk', scoreOk, lastOk, weightOk, adversaryOk,
    supportEq⟩ := Store.computeHonestFfgSupportForCurrentTarget_eq stateOk slotOk startOk supportOk
  obtain rfl := Except.ok.inj (totalOk'.symm.trans totalOk)
  have bounds := bounds state total' soFar score adversary slot epochStart participants
    stateOk totalOk slotOk startOk windowOk ⟨last, lastOk, weightOk, adversaryOk⟩ scoreOk
  have pulled := (e.reachable (fun w honest => (start w honest) ▸ Store.Reachable.anchor anchored)
    n u caller).getPulledUpHeadState_invariant sound stateOk
  have aligned := (pulled.aligned maxAligned params).1
  -- The pulled-up state's attesting sets are well formed.
  have sets : AttestingSetsWellFormed state := by
    by_cases pq : .pq ≤ fork
    · obtain ⟨-, -, anchorSets, lookahead⟩ := pqInputs pq
      exact (e.reachable (fun w honest => (start w honest) ▸ Store.Reachable.anchor anchored)
        n u caller).attestingSetsWellFormed_of_getPulledUpHeadState lookahead anchorSets stateOk
    · exact AttestingSetsWellFormed.of_lt (Nat.lt_of_not_le pq) state
  have unique : AttestingSetsNodup state := sets.nodup
  have dishonest : ∀ v ∈ ((e.world n).state u).equivocatingIndices, v ∉ J :=
    e.equivocatingIndices_honest slots (fun w honest v member => by
      rw [start w honest, Store.getForkchoiceStore_equivocatingIndices anchored] at member
      simp at member) n caller
  obtain ⟨counted, countedOk, _, scoreEq⟩ :=
    Store.getCurrentTargetScore_eq_stake stateOk targetOk totalOk scoreOk unique
  let scored := counted.toFinset.filter fun index => (match
      ((e.world n).state u).latestMessages[index]? with
    | none => false
    | some message => decide (index ∉ ((e.world n).state u).equivocatingIndices ∧
        (((e.world n).state u).getCheckpointForBlock message.root
          (getLatestMessageEpoch preset message)).toOption = some target)) = true
  let outside := {v ∈ counted.toFinset |
    v ∉ participants ∧ v ∈ J}
  obtain ⟨joint, alone⟩ := bounds counted countedOk
  let honest := scored.filter (· ∈ J)
  have countedActive : ∀ v ∈ counted,
      v ∈ (justificationVoters state (getCurrentEpoch state)).toFinset := by
    intro v member
    exact List.mem_toFinset.mpr (mem_of_filterM_ok countedOk member)
  have scoredMessage : ∀ v ∈ scored, ∃ message,
      ((e.world n).state u).latestMessages[v]? = some message ∧
      v ∉ ((e.world n).state u).equivocatingIndices ∧
      ((e.world n).state u).getCheckpointForBlock message.root
        (getLatestMessageEpoch preset message) = .ok target := by
    intro v member
    have test := (Finset.mem_filter.mp member).2
    cases found : ((e.world n).state u).latestMessages[v]? with
    | none => simp [found] at test
    | some message =>
      simp only [found, decide_eq_true_eq] at test
      refine ⟨message, rfl, test.1, ?_⟩
      cases read : ((e.world n).state u).getCheckpointForBlock message.root
          (getLatestMessageEpoch preset message) with
      | error error => simp [read, Except.toOption] at test
      | ok checkpoint =>
        have eq : checkpoint = target := by simpa [read, Except.toOption] using test.2
        exact congrArg Except.ok eq
  -- Each scored voter is in the committees that the rule reads, since it voted for the target.
  have inWindow : ∀ v ∈ scored, v ∈ participants := by
    intro v member
    obtain ⟨message, latest, _, checkpointOk⟩ := scoredMessage v member
    obtain ⟨attestation, targetEq, origin, _⟩ :=
      Execution.exists_attestation_of_latestMessages anchored start caller latest checkpointOk
    have currentTarget : ((e.world n).state u).getCurrentTarget config node.root =
        .ok attestation.data.target := by
      rw [targetEq]
      exact targetOk
    apply Execution.mem_window_of_target_or_stale anchored start anchorSlot
      (fun pq => ⟨(pqInputs pq).1, (pqInputs pq).2.1⟩) minLookahead maxLookahead ring stale
      caller bounded headRead slotOk startOk (lastSlot := slot - 1) _ _ currentTarget origin
    · obtain ⟨s, current, lt⟩ := origin.past
      have sEq := Except.ok.inj (current.symm.trans slotOk)
      subst s
      simp [subChecked, show (1 : Slot) ≤ slot by exact UInt64.le_iff_toNat_le.mpr (by
        have := UInt64.lt_iff_toNat_lt.mp lt; simp; omega)]
    · by_cases pq : .pq ≤ fork
      · have early : epochStart < slot := by
          obtain ⟨s, current, lt⟩ := origin.past
          have sEq := Except.ok.inj (current.symm.trans slotOk)
          subst s
          have epochRead : ((e.world n).state u).getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := by
            simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
          have voteEpoch := origin.targetEpoch.symm.trans (Store.epoch_eq_of_getCurrentTarget epochRead currentTarget)
          have le := Nat.div_mul_le_self attestation.data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
          change (computeEpochAtSlot preset attestation.data.slot).toNat * _ ≤ _ at le
          rw [voteEpoch, ← (computeStartSlotAtEpoch_ok_iff.mp startOk).2] at le
          exact UInt64.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mpr le) lt
        simpa [pastFfgParticipants, pq, early] using windowOk
      · simp only [subChecked] at lastOk
        split at lastOk <;> simp_all [pastFfgParticipants, subChecked, Except.mapError, bind, Except.bind]
  let members := Store.ffgPastMembers state participants
  have scoredIn : scored ⊆ members := by
    intro v m
    have c := List.mem_toFinset.mp (Finset.mem_filter.mp m).1
    by_cases pq : .pq ≤ fork
    · simpa [members, Store.ffgPastMembers, pq] using And.intro (inWindow v m) (List.mem_toFinset.mp (countedActive v c))
    · simp only [pq, ↓reduceDIte, getTotalActiveBalance, bind_ok_iff] at totalOk
      obtain ⟨_, activeOk, -⟩ := totalOk
      simp only [members, Store.ffgPastMembers, pq, ↓reduceIte]
      refine Store.mem_activeMembers.mpr ⟨inWindow v m, ?_⟩
      apply (mem_iff_of_getActiveValidatorIndicesChecked_ok sets.inRange activeOk).mp
      rw [getActiveValidatorIndicesChecked_ok activeOk]
      simpa [justificationVoters, pq] using List.mem_toFinset.mp (countedActive v c)
  -- The Byzantine cap covers counted Byzantine voters and the disjoint known equivocators.
  let equivs := members.filter (· ∈ ((e.world n).state u).equivocatingIndices)
  let w := fun v : ValidatorIndex => balanceAt state v.toNat
  have cap : config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat * stake w members ≤
      100 * (adversary.toNat + stake w equivs) := by
    -- At every fork the rule reads the committees of the slots from the epoch start to `t - 1`.
    have participantsOk : ((e.world n).state u).getCommitteesBetweenSlots config node.root
        epochStart last = .ok participants := by
      have lastEq := (subChecked_ok_iff.mp lastOk).2
      by_cases pq : .pq ≤ fork
      · by_cases early : epochStart < slot
        · have same : last = slot - 1 := UInt64.toNat_inj.mp (by
            rw [lastEq, UInt64.toNat_sub_of_le _ _ (subChecked_ok_iff.mp lastOk).1])
          simpa [pastFfgParticipants, pq, early, same] using windowOk
        · have empty : last < epochStart := UInt64.lt_iff_toNat_lt.mpr (by
            rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at early
            have one : (1 : Slot).toNat = 1 := rfl
            have positive := UInt64.le_iff_toNat_le.mp (subChecked_ok_iff.mp lastOk).1
            omega)
          have none : participants = ∅ := by
            simpa [pastFfgParticipants, pq, early, pure, Except.pure] using windowOk.symm
          rw [none]
          exact Store.getCommitteesBetweenSlots_of_gt empty
      · simpa [pastFfgParticipants, pq, lastOk, Except.mapError, bind, Except.bind] using windowOk
    obtain ⟨_, equiv, _, eqOk⟩ := Store.computeAdversarialWeight_eq_ok adversaryOk
    obtain ⟨ps, psOk, eq⟩ := Store.exists_stake_equivocatorsOf_of_getEquivocationScore eqOk
    rw [Except.ok.inj (psOk.symm.trans participantsOk)] at eq
    -- Each counted member is in the registry, and from PQ in the current core.
    have weighed : stake w members ≤ soFar.toNat := by
      by_cases pq : .pq ≤ fork
      · refine Store.stake_le_computeCommitteeWeightBetweenSlots_of_reads weightOk
          fun v member => ?_
        simp only [members, Store.ffgPastMembers, pq, ↓reduceIte, Finset.mem_filter,
          List.mem_toFinset] at member
        obtain ⟨inParticipants, voter⟩ := member
        simp only [justificationVoters, pq, ↓reduceDIte] at voter
        split at voter
        · rename_i set setOk
          have found : v.toNat < state.validators.data.size := sets.inRange pq _ set setOk v
            (Base.mem_mergeSort.mpr (List.mem_append.mpr (.inl voter)))
          refine ⟨fun ps' ok => ?_, _, Array.getElem?_eq_getElem found,
            fun before => absurd pq (Nat.not_le_of_lt before), fun pq' indices read => ?_⟩
          · obtain rfl := Except.ok.inj (ok.symm.trans participantsOk)
            exact Std.TreeSet.mem_toList.mp inParticipants
          · rw [Store.forkChoiceIndices_of_core pq' setOk, Except.ok.injEq] at read
            exact read ▸ voter
        · simp at voter
      · exact Store.stake_le_computeCommitteeWeightBetweenSlots
          (Store.ForkChoiceVotersCover.of_lt (Nat.lt_of_not_le pq) state) participantsOk weightOk
          fun _ m => Store.mem_activeMembers.mp
            (by simpa [members, Store.ffgPastMembers, pq] using m)
    have cover := Store.threshold_mul_stake_le_of_computeAdversarialWeight weightOk eqOk adversaryOk
      weighed
      (fun _ _ => Nat.mod_eq_zero_of_dvd (dvd_balanceAt_of_aligned aligned
        (Nat.dvd_of_mod_eq_zero increment) _))
    -- The equivocators the store weighs are the counted members that equivocate.
    have same : ((e.world n).state u).equivocatorsOf state participants = equivs := by
      by_cases pq : .pq ≤ fork
      · cases setOk : getAttestingSet state pq (getCurrentEpoch state) with
        | error err =>
          have none : getForkChoiceIndices state pq = .error (.accessor err) := by
            simp [getForkChoiceIndices, setOk, Except.mapError, bind, Except.bind]
          simp [equivs, members, Store.ffgPastMembers, Store.equivocatorsOf,
            Store.countedMembers, pq, none, justificationVoters, setOk]
        | ok set =>
          ext v
          have present : v ∈ set.core.data.toList →
              (state.validators.data[v.toNat]?).isSome := fun core => by
            have := sets.inRange pq _ set setOk v
              (Base.mem_mergeSort.mpr (List.mem_append.mpr (.inl core)))
            simp [Array.getElem?_eq_getElem this]
          simp only [equivs, members, Store.ffgPastMembers, Store.equivocatorsOf,
            Store.countedMembers, pq, ↓reduceDIte, ↓reduceIte,
            Store.forkChoiceIndices_of_core pq setOk,
            justificationVoters, setOk, Finset.mem_filter, List.mem_toFinset]
          constructor
          · rintro ⟨⟨inside, core, -⟩, equiv⟩
            exact ⟨⟨inside, core⟩, equiv⟩
          · rintro ⟨⟨inside, core⟩, equiv⟩
            exact ⟨⟨inside, core, present core⟩, equiv⟩
      · simp [equivs, members, Store.ffgPastMembers, Store.equivocatorsOf, Store.countedMembers, pq]
    rw [← eq, same] at cover
    exact cover
  have badIn : scored.filter (· ∉ J) ∪ equivs ⊆ members.filter (· ∉ J) := by
    intro v member
    rcases Finset.mem_union.mp member with member | member
    · exact Finset.mem_filter.mpr ⟨scoredIn (Finset.mem_filter.mp member).1,
        (Finset.mem_filter.mp member).2⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, dishonest v (Finset.mem_filter.mp member).2⟩
  have apart : Disjoint (scored.filter (· ∉ J)) equivs := by
    apply Finset.disjoint_left.mpr
    intro v member equiv
    exact (scoredMessage v (Finset.mem_filter.mp member).1).choose_spec.2.1
      (Finset.mem_filter.mp equiv).2
  have badBound := stake_mono (w := fun v => balanceAt state v.toNat) badIn
  rw [stake, Finset.sum_union apart, ← stake, ← stake] at badBound
  have splitStake : stake (fun v => balanceAt state v.toNat) honest +
      stake (fun v => balanceAt state v.toNat) (scored.filter (· ∉ J)) =
      stake (fun v => balanceAt state v.toNat) scored :=
    Finset.sum_filter_add_sum_filter_not scored (· ∈ J) _
  -- A scored voter is in the committees, so no honest scored voter is outside them.
  have disjoint : Disjoint honest outside := by
    apply Finset.disjoint_left.mpr
    intro v member other
    exact (Finset.mem_filter.mp other).2.1
      (inWindow v (Finset.mem_filter.mp member).1)
  refine ⟨honest ∪ outside, ?_, ?_⟩
  · intro v member
    rcases Finset.mem_union.mp member with member | member
    · obtain ⟨scoredMem, honestMem⟩ := Finset.mem_filter.mp member
      obtain ⟨message, latest, _, checkpointOk⟩ := scoredMessage v scoredMem
      obtain ⟨_, _, _, signs⟩ :=
        Execution.exists_attestation_of_latestMessages anchored start caller latest checkpointOk
      exact ⟨honestMem, countedActive v
        (List.mem_toFinset.mp (Finset.mem_filter.mp scoredMem).1), Or.inl signs⟩
    · obtain ⟨listed, absent, honest⟩ := Finset.mem_filter.mp member
      exact ⟨honest, countedActive v (List.mem_toFinset.mp listed), Or.inr absent⟩
  · have unionStake : stake (fun v => balanceAt state v.toNat) (honest ∪ outside) =
        stake (fun v => balanceAt state v.toNat) honest +
        stake (fun v => balanceAt state v.toNat) outside := Finset.sum_union disjoint
    change score.toNat = stake (fun v => balanceAt state v.toNat) scored at scoreEq
    rw [unionStake]
    change stake w (scored.filter (· ∉ J)) + stake w equivs ≤ stake w (members.filter (· ∉ J))
      at badBound
    change stake w honest + stake w (scored.filter (· ∉ J)) = stake w scored at splitStake
    change score.toNat = stake w scored at scoreEq
    change 300 * stake w (members.filter (· ∉ J)) + _ + _ ≤ 3 * (_ * stake w members) +
      300 * stake w outside at joint
    change _ → _ → _ ≤ 3 * stake w outside at alone
    change _ ≤ 3 * (stake w honest + stake w outside)
    by_cases low : score.toNat < adversary.toNat
    · -- The rule counts nothing so far, so the stake to come carries the margin.
      have := alone low (by omega)
      omega
    · -- What the adversary leaves of its share so far carries the margin too.
      omega

end Models.Network

end EthLib.Consensus
