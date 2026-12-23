module

public import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
public import EthLib.Consensus.Proofs.ForkChoice.Supporters
public import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.FilterM

/-!
# Proofs: from PQ each fork-choice weight reads the votes of one core

Each weight reads the latest messages and equivocations of the core of the state it names.

Source: pq/fork-choice.md:332-338, 345-416 and 452-604 at ff59f2288.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-! ## The validators that a weight counts -/

/-- A member of the core of a state's current epoch: a validator whose votes fork choice counts. -/
def InCurrentCore (state : BeaconState preset fork) (pq : .pq ≤ fork) (index : ValidatorIndex) :
    Prop :=
  ∃ attestingSet, getAttestingSet state pq (getCurrentEpoch state) = .ok attestingSet ∧
    index ∈ attestingSet.core.data.toList

/-- A validator of a state's registry that is not slashed. -/
def RegisteredUnslashed (state : BeaconState preset fork) (index : ValidatorIndex) : Prop :=
  ∃ validator, state.validators.data[index.toNat]? = some validator ∧ validator.slashed = false

/-- A read of the fork-choice voters gives the current core of the state. -/
private theorem getForkChoiceIndices_ok {pq : .pq ≤ fork} {state : BeaconState preset fork}
    {indices : List ValidatorIndex} (read : getForkChoiceIndices state pq = .ok indices)
    {index : ValidatorIndex} : index ∈ indices ↔ InCurrentCore state pq index := by
  unfold getForkChoiceIndices at read
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at read
  obtain ⟨attestingSet, held, rfl⟩ := read
  constructor
  · exact fun member => ⟨attestingSet, held, member⟩
  · rintro ⟨other, otherHeld, member⟩
    rw [held, Except.ok.injEq] at otherHeld
    exact otherHeld ▸ member

/-- An index of the unslashed balances of some voters is a voter, unslashed in the registry. -/
theorem voter_of_mem_unslashedBalancesOf {state : BeaconState preset fork}
    {voters : List ValidatorIndex} {entry : ValidatorIndex × Gwei}
    (member : entry ∈ unslashedBalancesOf state (some voters)) :
    entry.1 ∈ voters ∧ RegisteredUnslashed state entry.1 := by
  simp only [unslashedBalancesOf_eq, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.exists] at member
  obtain ⟨validator, position, inZip, flags, rfl⟩ := member
  have found := List.mem_zipIdx_iff_getElem?.mp inZip
  have lt : position < state.validators.data.size := by
    simpa using (List.getElem?_eq_some_iff.mp found).1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
  have marked := flags.1
  simp only [Option.map_some, Array.getD_eq_getD_getElem?, getElem?_markIndices, lt,
    ↓reduceIte, Option.getD_some, List.any_eq_true, beq_iff_eq] at marked
  obtain ⟨voter, voterMember, voterEq⟩ := marked
  -- The voter's position is the position read, so the voter is the index of the entry.
  have same : position.toUInt64 = voter := by
    rw [← voterEq, Nat.toUInt64_eq, UInt64.ofNat_toNat]
  refine ⟨same ▸ voterMember, validator, ?_, flags.2⟩
  rw [same, voterEq]
  simpa using found

/-- With every attesting set in the registry, the unslashed balances of the current core miss none.

Each core member names a validator, as the spec's read of its slashed flag needs. -/
theorem mem_unslashedBalancesOf_core_iff (pq : .pq ≤ fork) {state : BeaconState preset fork}
    (inRange : AttestingSetsInRange state) {attestingSet : AttestingSet preset}
    (held : getAttestingSet state pq (getCurrentEpoch state) = .ok attestingSet)
    (index : ValidatorIndex) :
    (index ∈ attestingSet.core.data.toList →
        ∃ validator, state.validators.data[index.toNat]? = some validator) ∧
      (index ∈ (unslashedBalancesOf state (some attestingSet.core.data.toList)).map (·.1) ↔
        index ∈ attestingSet.core.data.toList ∧ RegisteredUnslashed state index) := by
  have inside : index ∈ attestingSet.core.data.toList →
      index.toNat < state.validators.data.size := fun member =>
    inRange pq _ _ held index (Base.mem_mergeSort.mpr (List.mem_append.mpr (.inl member)))
  refine ⟨fun member => ⟨_, Array.getElem?_eq_getElem (inside member)⟩, ?_⟩
  constructor
  · intro member
    obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
    exact voter_of_mem_unslashedBalancesOf entryMember
  · rintro ⟨member, validator, found, unslashed⟩
    have lt := inside member
    refine List.mem_map.mpr ⟨(index, validator.effectiveBalance), ?_, rfl⟩
    simp only [unslashedBalancesOf_eq, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.exists]
    refine ⟨validator, index.toNat, List.mem_zipIdx_iff_getElem?.mpr (by simpa using found), ?_,
      by simp⟩
    simp only [Option.map_some, Array.getD_eq_getD_getElem?, getElem?_markIndices, lt,
      ↓reduceIte, Option.getD_some, unslashed, Bool.not_false, Bool.and_true]
    exact List.any_eq_true.mpr ⟨index, member, by simp⟩

namespace Store

/-! ## A store with other votes -/

/-- A store with other latest messages and other equivocators, and the same blocks and states. -/
def withVotes (store : Store preset fork)
    (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) : Store preset fork :=
  { store with latestMessages := messages, equivocatingIndices := equivocators }

/-- The other votes agree with the store's at each counted index.

They hold the same latest message, and the validator is an equivocator in both or in neither. -/
def VotesAgreeOn (store : Store preset fork)
    (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (counted : ValidatorIndex → Prop) : Prop :=
  ∀ index, counted index → messages[index]? = store.latestMessages[index]? ∧
    (index ∈ equivocators ↔ index ∈ store.equivocatingIndices)

/-- The other equivocators agree with the store's at each counted index. -/
def EquivocatorsAgreeOn (store : Store preset fork) (equivocators : List ValidatorIndex)
    (counted : ValidatorIndex → Prop) : Prop :=
  ∀ index, counted index → (index ∈ equivocators ↔ index ∈ store.equivocatingIndices)

/-- A walk to an ancestor reads the blocks of the store only. -/
theorem getAncestor_congr_blocks {first second : Store preset fork}
    (blocks : first.blocks = second.blocks) (node : ForkChoiceNode) (slot : Slot) :
    first.getAncestor node slot = second.getAncestor node slot := by
  induction node using getAncestor.induct first slot
  all_goals
    conv => lhs; rw [getAncestor]
    conv => rhs; rw [getAncestor]
    repeat' split
    all_goals simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  all_goals omega

section Frame

variable (config : Config) (store : Store preset fork)
  (messages : Std.TreeMap ValidatorIndex (LatestMessage fork)) (equivocators : List ValidatorIndex)

@[simp] theorem latestMessages_withVotes :
    (store.withVotes messages equivocators).latestMessages = messages := rfl

@[simp] theorem equivocatingIndices_withVotes :
    (store.withVotes messages equivocators).equivocatingIndices = equivocators := rfl

@[simp] theorem justifiedCheckpoint_withVotes :
    (store.withVotes messages equivocators).justifiedCheckpoint = store.justifiedCheckpoint := rfl

@[simp] theorem block_withVotes (root : Root) :
    (store.withVotes messages equivocators).block root = store.block root := rfl

@[simp] theorem blockState_withVotes (root : Root) :
    (store.withVotes messages equivocators).blockState root = store.blockState root := rfl

@[simp] theorem getAncestor_withVotes (node : ForkChoiceNode) (slot : Slot) :
    (store.withVotes messages equivocators).getAncestor node slot = store.getAncestor node slot :=
  getAncestor_congr_blocks (first := store.withVotes messages equivocators) (second := store) rfl
    node slot

@[simp] theorem isAncestor_withVotes (node ancestor : ForkChoiceNode) :
    (store.withVotes messages equivocators).isAncestor node ancestor =
      store.isAncestor node ancestor := by
  simp only [isAncestor, block_withVotes, getAncestor_withVotes]

@[simp] theorem getSupportedNode_withVotes (message : LatestMessage fork) :
    (store.withVotes messages equivocators).getSupportedNode message =
      store.getSupportedNode message := rfl

@[simp] theorem getCheckpointForBlock_withVotes (root : Root) (epoch : Epoch) :
    (store.withVotes messages equivocators).getCheckpointForBlock root epoch =
      store.getCheckpointForBlock root epoch := by
  simp only [getCheckpointForBlock, getCheckpointBlock, getAncestor_withVotes]

@[simp] theorem getCurrentTarget_withVotes (head : Root) :
    (store.withVotes messages equivocators).getCurrentTarget config head =
      store.getCurrentTarget config head := by
  simp only [getCurrentTarget, getCheckpointForBlock_withVotes]
  rfl

@[simp] theorem checkpointStates_withVotes :
    (store.withVotes messages equivocators).checkpointStates = store.checkpointStates := rfl

@[simp] theorem checkpointState_withVotes (checkpoint : Checkpoint) :
    (store.withVotes messages equivocators).checkpointState checkpoint =
      store.checkpointState checkpoint := rfl

@[simp] theorem computeCheckpointState_withVotes (checks : SignatureChecks) (target : Checkpoint) :
    (store.withVotes messages equivocators).computeCheckpointState config checks target =
      store.computeCheckpointState config checks target :=
  computeCheckpointState_congr (states := rfl)

@[simp] theorem getCheckpointState_withVotes (checkpoint : Checkpoint) :
    (store.withVotes messages equivocators).getCheckpointState config checkpoint =
      store.getCheckpointState config checkpoint := by
  simp only [getCheckpointState, storeTargetCheckpointState, checkpointStates_withVotes,
    computeCheckpointState_withVotes, checkpointState_withVotes]
  split
  · split
    · rfl
    · cases store.computeCheckpointState config SignatureChecks.bls
        ⟨config.IZAR_FORK_EPOCH, checkpoint.root⟩ <;> rfl
  · rfl

@[simp] theorem getPulledUpHeadState_withVotes (head : Root) :
    (store.withVotes messages equivocators).getPulledUpHeadState config head =
      store.getPulledUpHeadState config head := rfl

@[simp] theorem getSlotCommittee_withVotes (head : Root) (slot : Slot) :
    (store.withVotes messages equivocators).getSlotCommittee config head slot =
      store.getSlotCommittee config head slot := by
  simp only [getSlotCommittee, getAncestor_withVotes, blockState_withVotes]

/-- At one head the committees of a range are the same: they read no vote. -/
@[simp] theorem getCommitteesBetweenSlots_withVotes (head : Root) (startSlot endSlot : Slot) :
    (store.withVotes messages equivocators).getCommitteesBetweenSlots config head startSlot
        endSlot =
      store.getCommitteesBetweenSlots config head startSlot endSlot := by
  simp only [getCommitteesBetweenSlots, getSlotCommittee_withVotes]

end Frame

/-! ## Each weight reads the votes of one core -/

/-- From PQ the votes for a node read the latest messages and equivocations of one core.

That is the unslashed current core of the state that the score reads. -/
theorem getAttestationScore_withVotes (pq : .pq ≤ fork) (store : Store preset fork)
    (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (node : ForkChoiceNode)
    (state : BeaconState preset fork)
    (agree : store.VotesAgreeOn messages equivocators
      fun index => InCurrentCore state pq index ∧ RegisteredUnslashed state index) :
    (store.withVotes messages equivocators).getAttestationScore node state =
      store.getAttestationScore node state := by
  rw [getAttestationScore_eq_fold, getAttestationScore_eq_fold]
  cases balancesOk : forkChoiceBalances state with
  | error e => rfl
  | ok balances =>
    simp only [bind, Except.bind]
    -- Each counted entry is an unslashed member of the current core.
    obtain ⟨indices, indicesOk, rfl⟩ : ∃ indices, getForkChoiceIndices state pq = .ok indices ∧
        balances = unslashedBalancesOf state (some indices) := by
      rcases forkChoiceBalances_ok_cases balancesOk with ⟨notPq, -⟩ | ⟨pq', indices, read, same⟩
      · exact absurd pq notPq
      · exact ⟨indices, read, same⟩
    rw [foldlM_congr_mem _ 0 fun entry member total => ?_]
    obtain ⟨voter, unslashed⟩ := voter_of_mem_unslashedBalancesOf member
    obtain ⟨sameMessage, sameEquivocator⟩ :=
      agree entry.1 ⟨(getForkChoiceIndices_ok indicesOk).mp voter, unslashed⟩
    have contains : equivocators.contains entry.1 = store.equivocatingIndices.contains entry.1 :=
      Bool.eq_iff_iff.mpr (by simpa [List.contains_iff_mem] using sameEquivocator)
    obtain ⟨index, balance⟩ := entry
    simp only [latestMessages_withVotes, equivocatingIndices_withVotes, isAncestor_withVotes,
      getSupportedNode_withVotes, sameMessage, contains]

/-- A member of a committee of a head's slot, as the state after the head shuffles them. -/
def InHeadCommittees (store : Store preset fork) (headRoot : Root) (index : ValidatorIndex) :
    Prop :=
  ∃ headState headBlock count committeeIndex committee,
    store.blockState headRoot = .ok headState ∧ store.block headRoot = .ok headBlock ∧
    getCommitteeCountPerSlotChecked headState (computeEpochAtSlot preset headBlock.slot) =
      .ok count ∧
    committeeIndex < count.toNat ∧
    getBeaconCommittee headState headBlock.slot committeeIndex.toUInt64 = .ok committee ∧
    index ∈ committee

/-- Two loops over a list that run the same body at each item give the same result. -/
private theorem forIn_list_congr {m : Type → Type} [Monad m] {α β : Type} {items : List α}
    {init : β} {f g : α → β → m (ForInStep β)}
    (agree : ∀ item ∈ items, ∀ acc, f item acc = g item acc) :
    forIn items init f = forIn items init g := by
  induction items generalizing init with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.forIn_cons, agree item List.mem_cons_self]
    congr 1
    funext step
    cases step with
    | done => rfl
    | yield next => exact ih fun other member => agree other (List.mem_cons_of_mem _ member)

/-- Two loops over an array that run the same body at each item give the same result. -/
private theorem forIn_array_congr {m : Type → Type} [Monad m] {α β : Type} {items : Array α}
    {init : β} {f g : α → β → m (ForInStep β)}
    (agree : ∀ item ∈ items, ∀ acc, f item acc = g item acc) :
    forIn items init f = forIn items init g := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn_list_congr fun item member => agree item (Array.mem_toList_iff.mp member)

/-- From PQ a head's weakness reads the votes of the justified core.

Its score reads the latest messages and equivocations of the unslashed justified core.

Its extra weight reads the equivocations of the justified core's members in the head's committees.

Those committees come from the state after the head, which reads no vote. -/
theorem isHeadWeak_withVotes (pq : .pq ≤ fork) (config : Config) (store : Store preset fork)
    (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (headRoot : Root)
    (agree : ∀ justified,
      store.getCheckpointState config store.justifiedCheckpoint = .ok justified →
      store.VotesAgreeOn messages equivocators
          (fun index => InCurrentCore justified pq index ∧ RegisteredUnslashed justified index) ∧
        store.EquivocatorsAgreeOn equivocators
          (fun index => InCurrentCore justified pq index ∧ store.InHeadCommittees headRoot index)) :
    (store.withVotes messages equivocators).isHeadWeak config headRoot =
      store.isHeadWeak config headRoot := by
  unfold isHeadWeak
  simp only [getCheckpointState_withVotes, justifiedCheckpoint_withVotes, blockState_withVotes,
    block_withVotes]
  cases justifiedOk : store.getCheckpointState config store.justifiedCheckpoint with
  | error e => rfl
  | ok justified =>
    obtain ⟨votes, equivocations⟩ := agree justified justifiedOk
    simp only [bind, Except.bind]
    rw [getAttestationScore_withVotes pq store messages equivocators _ justified votes]
    simp only [pq, ↓reduceDIte]
    cases thresholdOk : calculateCommitteeFraction justified config.REORG_HEAD_WEIGHT_THRESHOLD with
    | error e => rfl
    | ok threshold =>
    cases stateOk : store.blockState headRoot with
    | error e => rfl
    | ok headState =>
    cases blockOk : store.block headRoot with
    | error e => rfl
    | ok headBlock =>
    cases scoreOk : store.getAttestationScore ⟨headRoot, .pending⟩ justified with
    | error e => rfl
    | ok score =>
    cases indicesOk : getForkChoiceIndices justified pq with
    | error e => rfl
    | ok indices =>
    simp only [pure, Except.pure]
    cases countOk : getCommitteeCountPerSlotChecked headState
        (computeEpochAtSlot preset headBlock.slot) with
    | error e => rfl
    | ok count =>
    simp only [Except.mapError, equivocatingIndices_withVotes]
    congr 1
    refine forIn_list_congr fun committeeIndex member acc => ?_
    cases committeeOk : getBeaconCommittee headState headBlock.slot committeeIndex.toUInt64 with
    | error e => rfl
    | ok committee =>
    simp only
    congr 1
    refine forIn_array_congr fun validator inCommittee acc' => ?_
    -- A counted equivocator is a member of the justified core in a head committee.
    by_cases inCore : validator ∈ indices
    · have same := equivocations validator ⟨(getForkChoiceIndices_ok indicesOk).mp inCore,
        headState, headBlock, count, committeeIndex, committee, stateOk, blockOk, countOk,
        List.mem_range.mp member, committeeOk, inCommittee⟩
      simp [Option.all, inCore, same]
    · simp [Option.all, inCore]

/-- At one head the weight of the committees of a range reads no vote. -/
theorem computeCommitteeWeightBetweenSlots_withVotes (config : Config) (store : Store preset fork)
    (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (head : Root) (balanceSource : BeaconState preset fork)
    (startSlot endSlot : Slot) :
    (store.withVotes messages equivocators).computeCommitteeWeightBetweenSlots config head
        balanceSource startSlot endSlot =
      store.computeCommitteeWeightBetweenSlots config head balanceSource startSlot endSlot := by
  simp only [computeCommitteeWeightBetweenSlots, computeCommitteeWeightAndMembers,
    getCommitteesBetweenSlots_withVotes]

/-- From PQ, at one head, the support of nodes reads the votes of one core's committee members.

They are the unslashed members of the balance source's current core in the committees. -/
theorem getNodeSupportBetweenSlots_withVotes (pq : .pq ≤ fork) (config : Config)
    (store : Store preset fork) (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (head : Root) (balanceSource : BeaconState preset fork)
    (nodes : List ForkChoiceNode) (startSlot endSlot : Slot)
    (agree : ∀ participants,
      store.getCommitteesBetweenSlots config head startSlot endSlot = .ok participants →
      store.VotesAgreeOn messages equivocators fun index => index ∈ participants ∧
        InCurrentCore balanceSource pq index ∧ RegisteredUnslashed balanceSource index) :
    (store.withVotes messages equivocators).getNodeSupportBetweenSlots config head balanceSource
        nodes startSlot endSlot =
      store.getNodeSupportBetweenSlots config head balanceSource nodes startSlot endSlot := by
  unfold getNodeSupportBetweenSlots
  simp only [getCommitteesBetweenSlots_withVotes]
  cases participantsOk : store.getCommitteesBetweenSlots config head startSlot endSlot with
  | error e => rfl
  | ok participants =>
    simp only [bind, Except.bind, pq, ↓reduceDIte]
    cases indicesOk : getForkChoiceIndices balanceSource pq with
    | error e => rfl
    | ok indices =>
      simp only [pure, Except.pure]
      split
      · rfl
      · rename_i counted countedOk
        simp only [sumGwei]
        rw [foldlM_congr_mem counted 0 fun index member total => ?_]
        -- Each counted index is an unslashed core member of the committees.
        have inside := mem_of_filterM_ok countedOk member
        have passes := passes_of_mem_filterM_ok countedOk member
        cases validatorOk : validatorAt balanceSource index with
        | error e => simp [validatorOk] at passes
        | ok validator =>
          have registered := getValidator_eq_ok_iff.mp (mapError_ok_iff.mp validatorOk)
          by_cases slashed : validator.slashed
          · simp [validatorOk, slashed] at passes
          have voter : index ∈ indices := by
            simpa [validatorOk, slashed, bind, Except.bind, pure, Except.pure,
              List.contains_iff_mem] using passes
          obtain ⟨sameMessage, sameEquivocator⟩ := agree participants participantsOk index
            ⟨Std.TreeSet.mem_toList.mp inside, (getForkChoiceIndices_ok indicesOk).mp voter,
              validator, registered, by simpa using slashed⟩
          simp only [latestMessages_withVotes, equivocatingIndices_withVotes,
            getSupportedNode_withVotes, sameMessage, sameEquivocator]

/-- From PQ the weight of some equivocators reads the equivocations of one core's members.

They are the members of the balance source's current core among the participants. -/
theorem getEquivocationScoreOf_withVotes (pq : .pq ≤ fork) (store : Store preset fork)
    (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (balanceSource : BeaconState preset fork)
    (participants : Std.TreeSet ValidatorIndex)
    (agree : store.EquivocatorsAgreeOn equivocators
      fun index => index ∈ participants ∧ InCurrentCore balanceSource pq index) :
    (store.withVotes messages equivocators).getEquivocationScoreOf balanceSource participants =
      store.getEquivocationScoreOf balanceSource participants := by
  unfold getEquivocationScoreOf
  simp only [equivocatingIndices_withVotes, pq, ↓reduceDIte]
  cases indicesOk : getForkChoiceIndices balanceSource pq with
  | error e => rfl
  | ok indices =>
    simp only [bind, Except.bind, pure, Except.pure, List.filter_filter]
    -- A kept participant is a core member, where the two agree.
    rw [List.filter_congr fun index member => ?_]
    by_cases voter : index ∈ indices
    · have same := agree index ⟨Std.TreeSet.mem_toList.mp member,
        (getForkChoiceIndices_ok indicesOk).mp voter⟩
      simp [same]
    · simp [voter]

/-- From PQ, at one head, the equivocation score reads the equivocations of one core's members.

They are the members of the balance source's current core in the committees of the range. -/
theorem getEquivocationScore_withVotes (pq : .pq ≤ fork) (config : Config)
    (store : Store preset fork) (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (head : Root) (balanceSource : BeaconState preset fork)
    (startSlot endSlot : Slot)
    (agree : ∀ participants,
      store.getCommitteesBetweenSlots config head startSlot endSlot = .ok participants →
      store.EquivocatorsAgreeOn equivocators
        fun index => index ∈ participants ∧ InCurrentCore balanceSource pq index) :
    (store.withVotes messages equivocators).getEquivocationScore config head balanceSource
        startSlot endSlot =
      store.getEquivocationScore config head balanceSource startSlot endSlot := by
  unfold getEquivocationScore
  simp only [getCommitteesBetweenSlots_withVotes]
  cases participantsOk : store.getCommitteesBetweenSlots config head startSlot endSlot with
  | error e => rfl
  | ok participants =>
    simp only [bind, Except.bind]
    exact getEquivocationScoreOf_withVotes pq store messages equivocators balanceSource
      participants (agree participants participantsOk)

/-- From PQ, at one head, the target score reads the votes of the pulled-up head state's core.

They are the unslashed members of that state's current core, and the target is the same. -/
theorem getCurrentTargetScore_withVotes (pq : .pq ≤ fork) (config : Config)
    (store : Store preset fork) (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (head : Root)
    (agree : ∀ state, store.getPulledUpHeadState config head = .ok state →
      store.VotesAgreeOn messages equivocators
        fun index => InCurrentCore state pq index ∧ RegisteredUnslashed state index) :
    (store.withVotes messages equivocators).getCurrentTargetScore config head =
      store.getCurrentTargetScore config head := by
  unfold getCurrentTargetScore
  simp only [getCurrentTarget_withVotes, getPulledUpHeadState_withVotes]
  cases targetOk : store.getCurrentTarget config head with
  | error e => rfl
  | ok target =>
    cases stateOk : store.getPulledUpHeadState config head with
    | error e => rfl
    | ok state =>
      simp only [bind, Except.bind, pq, ↓reduceDIte]
      cases heldOk : getAttestingSet state pq (getCurrentEpoch state) with
      | error e => rfl
      | ok attestingSet =>
        simp only [Functor.map, Except.map, Except.mapError]
        split
        · rfl
        · rename_i counted countedOk
          simp only [sumGwei]
          rw [foldlM_congr_mem counted 0 fun index member total => ?_]
          -- Each counted index is an unslashed member of the current core.
          have inside := mem_of_filterM_ok countedOk member
          have passes := passes_of_mem_filterM_ok countedOk member
          cases validatorOk : validatorAt state index with
          | error e => simp [validatorOk] at passes
          | ok validator =>
            have registered := getValidator_eq_ok_iff.mp (mapError_ok_iff.mp validatorOk)
            have unslashed : validator.slashed = false := by
              simpa [validatorOk, bind, Except.bind, pure, Except.pure] using passes
            obtain ⟨sameMessage, sameEquivocator⟩ := agree state stateOk index
              ⟨⟨attestingSet, heldOk, inside⟩, validator, registered, unslashed⟩
            simp only [latestMessages_withVotes, equivocatingIndices_withVotes,
              getCheckpointForBlock_withVotes, sameMessage, sameEquivocator]

end Store

end EthLib.Consensus
