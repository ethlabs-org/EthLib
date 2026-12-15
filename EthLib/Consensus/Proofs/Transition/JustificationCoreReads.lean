module

public import EthLib.Consensus.Proofs.Transition.EpochJustification
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Participation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Proofs: from PQ each justification test reads the target votes of one core

The previous test reads the previous epoch's core, the current test the current epoch's core.

Source: pq/beacon-chain.md:1384-1391 and 1862-1870 at ff59f2288.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Base.Fork}

/-! ## The flags that a test reads -/

/-- A state with other participation flags for the previous and the current epoch. -/
def BeaconState.withParticipation (state : BeaconState preset fork)
    (previous current : Since .altair fork (EpochParticipation preset fork)) :
    BeaconState preset fork :=
  { state with previousEpochParticipation := previous, currentEpochParticipation := current }

/-- The flags that the target balance of an epoch reads: the current epoch's, else the previous. -/
def participationAt (state : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch) :
    Array ParticipationFlags :=
  if epoch = getCurrentEpoch state then
    (state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data
  else (state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data

/-- Two lists of flags read alike for the members of an attesting set.

Each member, core or orbit, has an entry in both lists or in neither.

They agree on the timely target flag of each core member that is registered and unslashed. -/
def TargetFlagsAgree (state : BeaconState preset fork) (first second : Array ParticipationFlags)
    (attestingSet : AttestingSet preset) : Prop :=
  (∀ index ∈ attestingSet.members, first[index.toNat]?.isSome = second[index.toNat]?.isSome) ∧
    ∀ index ∈ attestingSet.core.data.toList, ∀ validator,
      state.validators.data[index.toNat]? = some validator → validator.slashed = false →
      first[index.toNat]?.map (hasFlag · TIMELY_TARGET_FLAG_INDEX) =
        second[index.toNat]?.map (hasFlag · TIMELY_TARGET_FLAG_INDEX)

/-- Lists of one length that agree on the timely target flag of each core member read alike. -/
theorem TargetFlagsAgree.of_size {state : BeaconState preset fork}
    {first second : Array ParticipationFlags} {attestingSet : AttestingSet preset}
    (sizes : first.size = second.size)
    (agree : ∀ index ∈ attestingSet.core.data.toList,
      first[index.toNat]?.map (hasFlag · TIMELY_TARGET_FLAG_INDEX) =
        second[index.toNat]?.map (hasFlag · TIMELY_TARGET_FLAG_INDEX)) :
    TargetFlagsAgree state first second attestingSet := by
  refine ⟨fun index _ => ?_, fun index member _ _ _ => agree index member⟩
  -- Each list has an entry exactly below its size, and the sizes agree.
  cases hFirst : first[index.toNat]? <;> cases hSecond : second[index.toNat]?
  · rfl
  · rw [Array.getElem?_eq_none_iff] at hFirst
    obtain ⟨lt, -⟩ := Array.getElem?_eq_some_iff.mp hSecond
    omega
  · rw [Array.getElem?_eq_none_iff] at hSecond
    obtain ⟨lt, -⟩ := Array.getElem?_eq_some_iff.mp hFirst
    omega
  · rfl

/-- The unslashed members of an epoch's core whose timely target flag is set, as PQ reads them.

They are the participants of the epoch that are in its core. -/
def coreTargetParticipants (state : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch) :
    Except AccessorError (List ValidatorIndex) := do
  let participants ← getUnslashedParticipatingIndices state (Nat.le_trans (by decide) pq)
    TIMELY_TARGET_FLAG_INDEX epoch
  let attestingSet ← getAttestingSet state pq epoch
  return participants.filter (attestingSet.core.data.contains ·)

/-- The core target balance is the total balance of the core target participants. -/
theorem getCoreTargetBalance_eq (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) :
    getCoreTargetBalance state pq epoch =
      coreTargetParticipants state pq epoch >>= getTotalBalance state := by
  simp only [getCoreTargetBalance, coreTargetParticipants, bind_assoc, pure_bind]

/-- From PQ the indices that a test counts are the core target participants. -/
theorem justificationTargetIndices_eq (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) :
    justificationTargetIndices state epoch =
      liftAccessor (coreTargetParticipants state pq epoch) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  unfold justificationTargetIndices targetIndices coreTargetParticipants
  simp only [altair, pq, ↓reduceDIte]
  cases getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX epoch <;>
    cases getAttestingSet state pq epoch <;> rfl

/-! ## The other flags change no read of a test -/

section Frame

variable (state : BeaconState preset fork) (previous current :
  Since .altair fork (EpochParticipation preset fork))

@[simp] theorem getCurrentEpoch_withParticipation :
    getCurrentEpoch (state.withParticipation previous current) = getCurrentEpoch state := rfl

@[simp] theorem getPreviousEpoch_withParticipation :
    getPreviousEpoch (state.withParticipation previous current) = getPreviousEpoch state := rfl

@[simp] theorem getAttestingSet_withParticipation (pq : .pq ≤ fork) (epoch : Epoch) :
    getAttestingSet (state.withParticipation previous current) pq epoch =
      getAttestingSet state pq epoch := rfl

@[simp] theorem getActiveValidatorIndicesChecked_withParticipation (epoch : Epoch) :
    getActiveValidatorIndicesChecked (state.withParticipation previous current) epoch =
      getActiveValidatorIndicesChecked state epoch := rfl

@[simp] theorem getValidator_withParticipation (index : ValidatorIndex) :
    getValidator (state.withParticipation previous current) index = getValidator state index := rfl

@[simp] theorem getTotalBalance_withParticipation (indices : List ValidatorIndex) :
    getTotalBalance (state.withParticipation previous current) indices =
      getTotalBalance state indices := rfl

@[simp] theorem getTotalCoreBalance_withParticipation (pq : .pq ≤ fork) :
    getTotalCoreBalance (state.withParticipation previous current) pq =
      getTotalCoreBalance state pq := rfl

end Frame

/-- One step of the read of the participants: a validator's flag and whether it is unslashed.

It reads the validator whatever the flag, where the spec reads it only for a set flag. -/
def targetFlagStep (flags : Array ParticipationFlags) (state : BeaconState preset fork)
    (index : ValidatorIndex) : Except AccessorError (ValidatorIndex × Bool) :=
  match flags[index.toNat]? with
  | some found => do
    let validator ← getValidator state index
    pure (index, hasFlag found TIMELY_TARGET_FLAG_INDEX && !validator.slashed)
  | none => throw (.indexOutOfRange index)

@[simp] theorem targetFlagStep_withParticipation (flags : Array ParticipationFlags)
    (state : BeaconState preset fork)
    (previous current : Since .altair fork (EpochParticipation preset fork)) :
    targetFlagStep flags (state.withParticipation previous current) = targetFlagStep flags state :=
  rfl

/-- From PQ the timely target participants of a recent epoch are read one validator at a time. -/
theorem getUnslashedParticipatingIndices_eq_steps (pq : .pq ≤ fork)
    (state : BeaconState preset fork) (epoch : Epoch) :
    getUnslashedParticipatingIndices state (Nat.le_trans (by decide) pq) TIMELY_TARGET_FLAG_INDEX
        epoch =
      if epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state then do
        let read ← (← getActiveValidatorIndicesChecked state epoch).mapM
          (targetFlagStep (participationAt state pq epoch) state)
        return (read.filter (·.2)).map (·.1)
      else throw (.epochNotRecent epoch (getPreviousEpoch state) (getCurrentEpoch state)) := by
  unfold getUnslashedParticipatingIndices
  dsimp only
  split
  · refine congrArg (getActiveValidatorIndicesChecked state epoch >>= ·) (funext fun active => ?_)
    refine congrArg (fun step => active.mapM step >>= fun (read : List (ValidatorIndex × Bool)) =>
      (pure ((read.filter (·.2)).map (·.1)) : Except AccessorError (List ValidatorIndex)))
      (funext fun index => ?_)
    unfold targetFlagStep participationAt
    generalize (if epoch = getCurrentEpoch state then
      (state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data
      else (state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data)[index.toNat]? =
      found
    cases found <;> rfl
  · rfl

/-- A successful map, then a map of each output, is a map of the mapped function. -/
private theorem map_mapM {α β γ ε : Type} (f : α → Except ε β) (φ : β → γ) (items : List α) :
    (items.mapM f).map (List.map φ) = items.mapM fun item => (f item).map φ := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    rw [List.mapM_cons, List.mapM_cons, ← ih]
    cases f item <;> cases rest.mapM f <;> rfl

/-- Keeping the flagged outputs, then the kept ones, reads each output through one map. -/
private theorem filter_map_filter_eq (keep : ValidatorIndex → Bool)
    (read : List (ValidatorIndex × Bool)) :
    ((read.filter (·.2)).map (·.1)).filter keep =
      ((read.map fun entry => (entry.1, entry.2 && keep entry.1)).filter (·.2)).map (·.1) := by
  induction read with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨index, flagged⟩ := entry
    cases flagged <;> cases kept : keep index <;> simp [kept, ih]

/-- A step read through the core filter depends on the flag of a registered unslashed core member.

Otherwise it depends only on whether the flag exists. -/
private theorem targetFlagStep_map_core (state : BeaconState preset fork)
    {first second : Array ParticipationFlags} (keep : ValidatorIndex → Bool)
    {index : ValidatorIndex} (present : first[index.toNat]?.isSome = second[index.toNat]?.isSome)
    (agree : keep index = true → ∀ validator,
      state.validators.data[index.toNat]? = some validator → validator.slashed = false →
      first[index.toNat]?.map (hasFlag · TIMELY_TARGET_FLAG_INDEX) =
        second[index.toNat]?.map (hasFlag · TIMELY_TARGET_FLAG_INDEX)) :
    (targetFlagStep second state index).map (fun entry => (entry.1, entry.2 && keep entry.1)) =
      (targetFlagStep first state index).map
        (fun entry => (entry.1, entry.2 && keep entry.1)) := by
  unfold targetFlagStep
  cases hFirst : first[index.toNat]? <;> cases hSecond : second[index.toNat]? <;>
    simp only [hFirst, hSecond, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      Bool.true_eq_false] at present
  · rfl
  rename_i found other
  cases registered : state.validators.data[index.toNat]? with
  | none => simp [getValidator, registered, Except.map, bind, Except.bind]
  | some validator =>
    have validatorOk : getValidator state index = .ok validator := by
      simp [getValidator, registered]
    cases kept : keep index
    · simp [validatorOk, kept, Except.map, bind, Except.bind, pure, Except.pure]
    cases slashed : validator.slashed
    · have same := agree kept validator registered slashed
      simp only [hFirst, hSecond, Option.map_some, Option.some.injEq] at same
      simp [validatorOk, kept, slashed, same, Except.map, bind, Except.bind, pure, Except.pure]
    · simp [validatorOk, kept, slashed, Except.map, bind, Except.bind, pure, Except.pure]

/-- The core target participants of an epoch read the timely target flags of its core only.

Flags that read alike for the epoch's attesting set give them. -/
theorem coreTargetParticipants_withParticipation (pq : .pq ≤ fork)
    (state : BeaconState preset fork)
    (previous current : Since .altair fork (EpochParticipation preset fork)) (epoch : Epoch)
    (agree : ∀ attestingSet, getAttestingSet state pq epoch = .ok attestingSet →
      TargetFlagsAgree state (participationAt state pq epoch)
        (participationAt (state.withParticipation previous current) pq epoch)
        attestingSet) :
    coreTargetParticipants (state.withParticipation previous current) pq epoch =
      coreTargetParticipants state pq epoch := by
  unfold coreTargetParticipants
  rw [getUnslashedParticipatingIndices_eq_steps pq, getUnslashedParticipatingIndices_eq_steps pq]
  simp only [getCurrentEpoch_withParticipation, getPreviousEpoch_withParticipation,
    getActiveValidatorIndicesChecked_withParticipation, getAttestingSet_withParticipation,
    targetFlagStep_withParticipation]
  by_cases recent : epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state
  · simp only [recent, ↓reduceIte]
    cases held : getAttestingSet state pq epoch with
    | error e =>
      simp [getActiveValidatorIndicesChecked, pq, held, bind, Except.bind]
    | ok attestingSet =>
      obtain ⟨present, flags⟩ := agree attestingSet held
      simp only [getActiveValidatorIndicesChecked, pq, ↓reduceDIte, held, bind, Except.bind,
        pure, Except.pure]
      -- Read through the core filter, the two maps agree at each member.
      have key := congrArg id (show
        (attestingSet.members.mapM (targetFlagStep
          (participationAt (state.withParticipation previous current) pq epoch) state)).map
            (List.map fun entry => (entry.1, entry.2 && attestingSet.core.data.contains entry.1)) =
        (attestingSet.members.mapM (targetFlagStep (participationAt state pq epoch) state)).map
            (List.map fun entry => (entry.1, entry.2 && attestingSet.core.data.contains entry.1))
        from by
          rw [map_mapM, map_mapM]
          refine mapM_congr fun index member =>
            targetFlagStep_map_core state _ (present index member) fun kept => ?_
          exact flags index (by simpa using kept))
      cases hSecond : attestingSet.members.mapM (targetFlagStep
          (participationAt (state.withParticipation previous current) pq epoch) state) <;>
        cases hFirst : attestingSet.members.mapM
          (targetFlagStep (participationAt state pq epoch) state) <;>
        simp only [hFirst, hSecond, id, Except.map, Except.error.injEq, Except.ok.injEq,
          reduceCtorEq] at key ⊢
      · exact key
      · rw [filter_map_filter_eq, filter_map_filter_eq, key]
  · simp [recent, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The core target balance of an epoch reads the timely target flags of its core only. -/
theorem getCoreTargetBalance_withParticipation (pq : .pq ≤ fork)
    (state : BeaconState preset fork)
    (previous current : Since .altair fork (EpochParticipation preset fork)) (epoch : Epoch)
    (agree : ∀ attestingSet, getAttestingSet state pq epoch = .ok attestingSet →
      TargetFlagsAgree state (participationAt state pq epoch)
        (participationAt (state.withParticipation previous current) pq epoch)
        attestingSet) :
    getCoreTargetBalance (state.withParticipation previous current) pq epoch =
      getCoreTargetBalance state pq epoch := by
  rw [getCoreTargetBalance_eq, getCoreTargetBalance_eq,
    coreTargetParticipants_withParticipation pq state previous current epoch agree]
  rfl

/-- The indices that a test counts read the timely target flags of the tested core only. -/
theorem justificationTargetIndices_withParticipation (pq : .pq ≤ fork)
    (state : BeaconState preset fork)
    (previous current : Since .altair fork (EpochParticipation preset fork)) (epoch : Epoch)
    (agree : ∀ attestingSet, getAttestingSet state pq epoch = .ok attestingSet →
      TargetFlagsAgree state (participationAt state pq epoch)
        (participationAt (state.withParticipation previous current) pq epoch)
        attestingSet) :
    justificationTargetIndices (state.withParticipation previous current) epoch =
      justificationTargetIndices state epoch := by
  rw [justificationTargetIndices_eq _ pq, justificationTargetIndices_eq _ pq,
    coreTargetParticipants_withParticipation pq state previous current epoch agree]

/-- A test of justification reads the timely target flags of the tested epoch's core only.

Its total is the current core's balance, which reads no flag. -/
theorem stepJustifies_withParticipation_iff (pq : .pq ≤ fork)
    (state : BeaconState preset fork)
    (previous current : Since .altair fork (EpochParticipation preset fork)) (recent : Bool)
    (agree : ∀ attestingSet, getAttestingSet state pq
        (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok attestingSet →
      TargetFlagsAgree state
        (participationAt state pq
          (if recent then getCurrentEpoch state else getPreviousEpoch state))
        (participationAt (state.withParticipation previous current) pq
          (if recent then getCurrentEpoch state else getPreviousEpoch state))
        attestingSet) :
    StepJustifies (state.withParticipation previous current) recent ↔
      StepJustifies state recent := by
  unfold StepJustifies
  rw [getCurrentEpoch_withParticipation, getPreviousEpoch_withParticipation,
    justificationTargetIndices_withParticipation pq state previous current _ agree]
  simp only [pq, ↓reduceDIte, getTotalCoreBalance_withParticipation,
    getTotalBalance_withParticipation]

/-- Weighing the balances reads no participation flag. -/
theorem weighJustificationAndFinalization_withParticipation (state : BeaconState preset fork)
    (previous current : Since .altair fork (EpochParticipation preset fork))
    (total previousBalance currentBalance : Gwei) :
    weighJustificationAndFinalization (state.withParticipation previous current) total
        previousBalance currentBalance =
      (·.withParticipation previous current) <$>
        weighJustificationAndFinalization state total previousBalance currentBalance := by
  simp only [weighJustificationAndFinalization, map_bind, map_pure]
  rfl

/-- From PQ justification and finalization read the timely target flags of two cores only.

The previous test reads the previous epoch's core, and the current test the current epoch's core.

With flags that agree there, the result differs only in the flags it carries. -/
theorem processJustificationAndFinalization_withParticipation (pq : .pq ≤ fork)
    (state : BeaconState preset fork)
    (previous current : Since .altair fork (EpochParticipation preset fork))
    (previousAgree : ∀ attestingSet,
      getAttestingSet state pq (getPreviousEpoch state) = .ok attestingSet →
      TargetFlagsAgree state (participationAt state pq (getPreviousEpoch state))
        (participationAt (state.withParticipation previous current) pq (getPreviousEpoch state))
        attestingSet)
    (currentAgree : ∀ attestingSet,
      getAttestingSet state pq (getCurrentEpoch state) = .ok attestingSet →
      TargetFlagsAgree state (participationAt state pq (getCurrentEpoch state))
        (participationAt (state.withParticipation previous current) pq (getCurrentEpoch state))
        attestingSet) :
    processJustificationAndFinalization (state.withParticipation previous current) =
      (·.withParticipation previous current) <$> processJustificationAndFinalization state := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  unfold processJustificationAndFinalization processJustificationAndFinalizationAltair
  simp only [altair, pq, ↓reduceDIte, getCurrentEpoch_withParticipation,
    getPreviousEpoch_withParticipation, getTotalCoreBalance_withParticipation,
    getCoreTargetBalance_withParticipation pq state previous current _ previousAgree,
    getCoreTargetBalance_withParticipation pq state previous current _ currentAgree,
    weighJustificationAndFinalization_withParticipation]
  split
  · rfl
  · simp only [map_bind]

/-! ## The test on the raw stakes -/

/-- Whether a validator is unslashed and has the timely target flag of an epoch. -/
def coreTargetVoter (state : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch)
    (index : ValidatorIndex) : Bool :=
  (participationAt state pq epoch)[index.toNat]?.any (hasFlag · TIMELY_TARGET_FLAG_INDEX) &&
    state.validators.data[index.toNat]?.any (!·.slashed)

/-- The raw stake `B` of a core: its effective balances, slashed members included. -/
def coreStake (state : BeaconState preset fork) (attestingSet : AttestingSet preset) : ℕ :=
  stake (fun index => balanceAt state index.toNat) attestingSet.core.data.toList.toFinset

/-- The raw stake `V` of a core's members that are unslashed timely target voters of an epoch. -/
def coreTargetStake (state : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch)
    (attestingSet : AttestingSet preset) : ℕ :=
  stake (fun index => balanceAt state index.toNat)
    (attestingSet.core.data.toList.toFinset.filter (coreTargetVoter state pq epoch · = true))

/-- The core target participants of an epoch are its core's unslashed timely target voters. -/
theorem mem_coreTargetParticipants_iff (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {attestingSet : AttestingSet preset}
    (computed : coreTargetParticipants state pq epoch = .ok indices)
    (held : getAttestingSet state pq epoch = .ok attestingSet) (index : ValidatorIndex) :
    index ∈ indices ↔
      index ∈ attestingSet.core.data.toList ∧ coreTargetVoter state pq epoch index = true := by
  unfold coreTargetParticipants at computed
  obtain ⟨participants, participantsOk, kept⟩ := bind_ok_iff.mp computed
  simp only [held, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at kept
  subst kept
  constructor
  · intro member
    obtain ⟨participant, inCore⟩ := List.mem_filter.mp member
    obtain ⟨-, ⟨validator, validatorOk, unslashed⟩, flags, found, flagged⟩ :=
      mem_getUnslashedParticipatingIndices participantsOk index participant
    have registered : state.validators.data[index.toNat]? = some validator := by
      unfold getValidator at validatorOk
      split at validatorOk <;> simp_all
    refine ⟨by simpa using inCore, ?_⟩
    unfold coreTargetVoter participationAt
    simp [found, flagged, registered, unslashed]
  · rintro ⟨inCore, voter⟩
    refine List.mem_filter.mpr ⟨?_, by simpa using inCore⟩
    rw [getUnslashedParticipatingIndices_eq_steps pq] at participantsOk
    split at participantsOk
    · simp only [getActiveValidatorIndicesChecked, pq, ↓reduceDIte, held, bind, Except.bind,
        pure, Except.pure] at participantsOk
      cases read : attestingSet.members.mapM
          (targetFlagStep (participationAt state pq epoch) state) with
      | error e => simp [read] at participantsOk
      | ok entries =>
        simp only [read, Except.ok.injEq] at participantsOk
        subst participantsOk
        have member : index ∈ attestingSet.members :=
          Base.mem_mergeSort.mpr (List.mem_append.mpr (.inl inCore))
        obtain ⟨entry, entryMember, step⟩ := exists_mem_of_mapM_ok read member
        unfold coreTargetVoter at voter
        unfold targetFlagStep at step
        cases found : (participationAt state pq epoch)[index.toNat]? <;>
          cases registered : state.validators.data[index.toNat]? <;>
          simp only [found, registered, Option.any_none, Option.any_some, Bool.false_and,
            Bool.and_false, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
            reduceCtorEq] at voter
        rename_i flags validator
        have validatorOk : getValidator state index = .ok validator := by
          simp [getValidator, registered]
        simp only [found, validatorOk, bind, Except.bind, pure, Except.pure, voter.1, voter.2,
          Bool.not_false, Bool.and_self, Except.ok.injEq] at step
        subst step
        exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨entryMember, rfl⟩, rfl⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at participantsOk

/-- From PQ the test of an epoch is `3 max(I, V) ≥ 2 max(I, B)`, past the first two epochs.

`B` is the raw stake of the current core, and `V` that of the tested core's target voters.

`I` is one increment, and the two reads of the test must succeed. -/
theorem stepJustifies_iff_stake (pq : .pq ≤ fork) {state : BeaconState preset fork}
    (recent : Bool) {now tested : AttestingSet preset} {total balance : Gwei}
    (nowHeld : getAttestingSet state pq (getCurrentEpoch state) = .ok now)
    (testedHeld : getAttestingSet state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok tested)
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (balanceOk : getCoreTargetBalance state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok balance) :
    StepJustifies state recent ↔ GENESIS_EPOCH + 1 < getCurrentEpoch state ∧
      2 * max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (coreStake state now) ≤
        3 * max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (coreTargetStake state pq
          (if recent then getCurrentEpoch state else getPreviousEpoch state) tested) := by
  rw [getCoreTargetBalance_eq] at balanceOk
  obtain ⟨indices, indicesOk, indicesBalance⟩ := bind_ok_iff.mp balanceOk
  -- The total is the current core's balance, so its value is `max(I, B)`.
  have totalNat : total.toNat =
      max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (coreStake state now) := by
    simp only [getTotalCoreBalance, nowHeld, bind, Except.bind] at totalOk
    exact (getTotalBalance_ok_iff_stake.mp totalOk).2.2
  -- The counted indices are the tested core's target voters, so the balance is `max(I, V)`.
  have voters : indices.toFinset = tested.core.data.toList.toFinset.filter
      (coreTargetVoter state pq
        (if recent then getCurrentEpoch state else getPreviousEpoch state) · = true) := by
    ext index
    simp only [List.mem_toFinset, Finset.mem_filter,
      mem_coreTargetParticipants_iff pq indicesOk testedHeld]
  have balanceNat : balance.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (coreTargetStake state pq
        (if recent then getCurrentEpoch state else getPreviousEpoch state) tested) := by
    rw [(getTotalBalance_ok_iff_stake.mp indicesBalance).2.2, voters]
    rfl
  unfold StepJustifies
  simp only [justificationTargetIndices_eq state pq, pq, ↓reduceDIte, liftAccessor_ok]
  constructor
  · rintro ⟨late, read, readTotal, readBalance, readOk, readTotalOk, readBalanceOk, passed⟩
    rw [indicesOk, Except.ok.injEq] at readOk
    subst readOk
    rw [totalOk, Except.ok.injEq] at readTotalOk
    rw [indicesBalance, Except.ok.injEq] at readBalanceOk
    subst readTotalOk readBalanceOk
    exact ⟨late, totalNat ▸ balanceNat ▸ passed⟩
  · rintro ⟨late, passed⟩
    exact ⟨late, indices, total, balance, indicesOk, totalOk, indicesBalance,
      totalNat ▸ balanceNat ▸ passed⟩

/-- With `2 I ≤ B` the floors change nothing: the test is `3 V ≥ 2 B`. -/
private theorem two_mul_max_le_three_mul_max_iff_of_le {floor total part : ℕ}
    (large : 2 * floor ≤ total) :
    2 * max floor total ≤ 3 * max floor part ↔ 2 * total ≤ 3 * part := by
  simp only [Nat.max_def]
  split_ifs <;> omega

/-- With `V = 0` the test is `2 max(I, B) ≤ 3 I`, which is `2 B ≤ 3 I`. -/
private theorem two_mul_max_le_three_mul_max_zero_iff {floor total : ℕ} :
    2 * max floor total ≤ 3 * max floor 0 ↔ 2 * total ≤ 3 * floor := by
  simp only [Nat.max_def]
  split_ifs <;> omega

/-- For a whole number of increments, `2 B ≤ 3 I` is `B < 2 I`. -/
private theorem two_mul_le_three_mul_iff_of_dvd {floor total : ℕ} (positive : 0 < floor)
    (divides : floor ∣ total) : 2 * total ≤ 3 * floor ↔ total < 2 * floor := by
  obtain ⟨count, rfl⟩ := divides
  rw [Nat.mul_left_comm 2 floor count, Nat.mul_comm 3 floor, Nat.mul_comm 2 floor,
    Nat.mul_le_mul_left_iff positive, Nat.mul_lt_mul_left positive]
  omega

/-- From PQ, with a current core stake of two increments or more, the test is `3 V ≥ 2 B`. -/
theorem stepJustifies_iff_of_two_increments_le (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (recent : Bool) {now tested : AttestingSet preset}
    {total balance : Gwei}
    (nowHeld : getAttestingSet state pq (getCurrentEpoch state) = .ok now)
    (testedHeld : getAttestingSet state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok tested)
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (balanceOk : getCoreTargetBalance state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok balance)
    (large : 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ coreStake state now) :
    StepJustifies state recent ↔ GENESIS_EPOCH + 1 < getCurrentEpoch state ∧
      2 * coreStake state now ≤ 3 * coreTargetStake state pq
        (if recent then getCurrentEpoch state else getPreviousEpoch state) tested := by
  rw [stepJustifies_iff_stake pq recent nowHeld testedHeld totalOk balanceOk,
    two_mul_max_le_three_mul_max_iff_of_le large]

/-- From PQ, with no target stake in the tested core, the test passes exactly when `2 B ≤ 3 I`. -/
theorem stepJustifies_iff_of_coreTargetStake_eq_zero (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (recent : Bool) {now tested : AttestingSet preset}
    {total balance : Gwei}
    (nowHeld : getAttestingSet state pq (getCurrentEpoch state) = .ok now)
    (testedHeld : getAttestingSet state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok tested)
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (balanceOk : getCoreTargetBalance state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok balance)
    (none : coreTargetStake state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) tested = 0) :
    StepJustifies state recent ↔ GENESIS_EPOCH + 1 < getCurrentEpoch state ∧
      2 * coreStake state now ≤ 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  rw [stepJustifies_iff_stake pq recent nowHeld testedHeld totalOk balanceOk, none,
    two_mul_max_le_three_mul_max_zero_iff]

/-- From PQ, with aligned balances and no target stake, the test passes exactly when `B < 2 I`.

Each effective balance must be a whole number of increments, and the increment positive. -/
theorem stepJustifies_iff_of_coreTargetStake_eq_zero_of_aligned (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (recent : Bool) {now tested : AttestingSet preset}
    {total balance : Gwei}
    (nowHeld : getAttestingSet state pq (getCurrentEpoch state) = .ok now)
    (testedHeld : getAttestingSet state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok tested)
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (balanceOk : getCoreTargetBalance state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) = .ok balance)
    (none : coreTargetStake state pq
      (if recent then getCurrentEpoch state else getPreviousEpoch state) tested = 0)
    (aligned : EffectiveBalancesAligned state)
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    StepJustifies state recent ↔ GENESIS_EPOCH + 1 < getCurrentEpoch state ∧
      coreStake state now < 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  -- Each balance is a whole number of increments, so their sum is.
  have divides : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣ coreStake state now := by
    unfold coreStake stake
    exact Finset.dvd_sum fun (index : ValidatorIndex) _ =>
      dvd_balanceAt_of_aligned aligned (dvd_refl _) index.toNat
  rw [stepJustifies_iff_of_coreTargetStake_eq_zero pq recent nowHeld testedHeld totalOk balanceOk
    none, two_mul_le_three_mul_iff_of_dvd positive divides]

end EthLib.Consensus
