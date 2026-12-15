module

public import EthLib.Consensus.Proofs.ForkChoice.HeadVoteReads

/-!
# Proofs: from PQ fast confirmation reads the votes of four cores

They are the cores of the justified state, of the two balance sources, and of the pulled-up head.

Source: phase0/fast-confirmation.md:243-275, 585-725 and 770-1063 at c9ff9d9a8.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

namespace Store

/-- Agreement on a set of validators gives agreement on each smaller set. -/
theorem VotesAgreeOn.mono {store : Store preset fork}
    {messages : Std.TreeMap ValidatorIndex (LatestMessage fork)}
    {equivocators : List ValidatorIndex} {counted fewer : ValidatorIndex → Prop}
    (agree : store.VotesAgreeOn messages equivocators counted)
    (within : ∀ index, fewer index → counted index) :
    store.VotesAgreeOn messages equivocators fewer :=
  fun index member => agree index (within index member)

/-- Agreement of the equivocators on a set gives agreement on each smaller set. -/
theorem EquivocatorsAgreeOn.mono {store : Store preset fork} {equivocators : List ValidatorIndex}
    {counted fewer : ValidatorIndex → Prop}
    (agree : store.EquivocatorsAgreeOn equivocators counted)
    (within : ∀ index, fewer index → counted index) :
    store.EquivocatorsAgreeOn equivocators fewer :=
  fun index member => agree index (within index member)

/-- The votes of a state's current core agree.

The latest messages and equivocations agree at each member that is unslashed in that state.

The equivocations also agree at each slashed member, since equivocation weights count them. -/
def CoreVotesAgree (pq : .pq ≤ fork) (store : Store preset fork)
    (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (state : BeaconState preset fork) : Prop :=
  store.VotesAgreeOn messages equivocators
      (fun index => InCurrentCore state pq index ∧ RegisteredUnslashed state index) ∧
    store.EquivocatorsAgreeOn equivocators (InCurrentCore state pq)

/-! ## The reads of fast confirmation that hold no vote -/

section Frame

variable (config : Config) (store : Store preset fork)
  (messages : Std.TreeMap ValidatorIndex (LatestMessage fork)) (equivocators : List ValidatorIndex)

@[simp] theorem getBlockEpoch_withVotes (root : Root) :
    (store.withVotes messages equivocators).getBlockEpoch root = store.getBlockEpoch root := rfl

@[simp] theorem computeCommitteeWeightAndMembers_withVotes (head : Root)
    (balanceSource : BeaconState preset fork) (startSlot endSlot : Slot) :
    (store.withVotes messages equivocators).computeCommitteeWeightAndMembers config head
        balanceSource startSlot endSlot =
      store.computeCommitteeWeightAndMembers config head balanceSource startSlot endSlot := by
  simp only [computeCommitteeWeightAndMembers, getCommitteesBetweenSlots_withVotes]

/-- The roots back to a terminal block read the blocks only. -/
@[simp] theorem getAncestorRoots_withVotes (root terminal : Root) (acc : List Root) :
    (store.withVotes messages equivocators).getAncestorRoots root terminal acc =
      store.getAncestorRoots root terminal acc := by
  induction root, acc using getAncestorRoots.induct store
  all_goals
    conv => lhs; rw [getAncestorRoots]
    conv => rhs; rw [getAncestorRoots]
    repeat' split
    all_goals simp_all [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  all_goals omega

@[simp] theorem updateFastConfirmationVariables_withVotes (fcr : FastConfirmationStore)
    (head : Root) :
    (store.withVotes messages equivocators).updateFastConfirmationVariables config fcr head =
      store.updateFastConfirmationVariables config fcr head := rfl

end Frame

/-! ## At a fixed head, each function reads the votes of the cores it names -/

section FixedHead

variable (pq : .pq ≤ fork) (config : Config) (store : Store preset fork)
  (messages : Std.TreeMap ValidatorIndex (LatestMessage fork)) (equivocators : List ValidatorIndex)

/-- From PQ the adversarial weight of a range reads the equivocations of the source's core. -/
theorem computeAdversarialWeight_withVotes (head : Root) (balanceSource : BeaconState preset fork)
    (startSlot endSlot : Slot)
    (agree : CoreVotesAgree pq store messages equivocators balanceSource) :
    (store.withVotes messages equivocators).computeAdversarialWeight config head balanceSource
        startSlot endSlot =
      store.computeAdversarialWeight config head balanceSource startSlot endSlot := by
  unfold computeAdversarialWeight
  simp only [computeCommitteeWeightAndMembers_withVotes, getCommitteesBetweenSlots_withVotes,
    getEquivocationScoreOf_withVotes pq store messages equivocators balanceSource _
      (agree.2.mono fun _ member => member.2)]

/-- From PQ the adversarial weight for a block reads the equivocations of the source's core. -/
theorem getAdversarialWeight_withVotes (head : Root) (balanceSource : BeaconState preset fork)
    (root : Root) (agree : CoreVotesAgree pq store messages equivocators balanceSource) :
    (store.withVotes messages equivocators).getAdversarialWeight config head balanceSource root =
      store.getAdversarialWeight config head balanceSource root := by
  unfold getAdversarialWeight
  simp only [getCurrentSlot_withVotes, block_withVotes, getBlockEpoch_withVotes,
    computeAdversarialWeight_withVotes pq config store messages equivocators head balanceSource _ _
      agree]

/-- From PQ the discount for empty slots reads the votes of the source's core. -/
theorem computeEmptySlotSupportDiscount_withVotes (head : Root)
    (balanceSource : BeaconState preset fork) (root : Root)
    (agree : CoreVotesAgree pq store messages equivocators balanceSource) :
    (store.withVotes messages equivocators).computeEmptySlotSupportDiscount config head
        balanceSource root =
      store.computeEmptySlotSupportDiscount config head balanceSource root := by
  unfold computeEmptySlotSupportDiscount
  simp only [block_withVotes, getAncestor_withVotes,
    getNodeSupportBetweenSlots_withVotes pq config store messages equivocators head balanceSource
      _ _ _ fun _ _ => agree.1.mono fun _ member => member.2,
    computeAdversarialWeight_withVotes pq config store messages equivocators head balanceSource _ _
      agree]

/-- From PQ the safety threshold of a block reads the votes of the source's core. -/
theorem computeSafetyThreshold_withVotes (head root : Root)
    (balanceSource : BeaconState preset fork)
    (agree : CoreVotesAgree pq store messages equivocators balanceSource) :
    (store.withVotes messages equivocators).computeSafetyThreshold config head root balanceSource =
      store.computeSafetyThreshold config head root balanceSource := by
  unfold computeSafetyThreshold
  simp only [getCurrentSlot_withVotes, block_withVotes,
    computeCommitteeWeightBetweenSlots_withVotes,
    computeEmptySlotSupportDiscount_withVotes pq config store messages equivocators head
      balanceSource root agree,
    getAdversarialWeight_withVotes pq config store messages equivocators head balanceSource root
      agree]

/-- From PQ whether a block is safe for LMD-GHOST reads the votes of the source's core.

The votes come from the tally of the source, in each store. -/
theorem isOneConfirmed_withVotes (optimistic : OptimisticStore preset fork) (head : Root)
    (balanceSource : BeaconState preset fork) (root : Root)
    (agree : CoreVotesAgree pq store messages equivocators balanceSource) :
    (store.withVotes messages equivocators).isOneConfirmed config optimistic head balanceSource
        ((store.withVotes messages equivocators).tallyVotes balanceSource) root =
      store.isOneConfirmed config optimistic head balanceSource
        (store.tallyVotes balanceSource) root := by
  -- The score from the tally of a state is the attestation score in that state.
  have score : (store.withVotes messages equivocators).scoreFromTally
      ((store.withVotes messages equivocators).tallyVotes balanceSource) ⟨root, .pending⟩ =
      store.scoreFromTally (store.tallyVotes balanceSource) ⟨root, .pending⟩ :=
    getAttestationScore_withVotes pq store messages equivocators _ balanceSource agree.1
  unfold isOneConfirmed
  simp only [score, block_withVotes,
    computeSafetyThreshold_withVotes pq config store messages equivocators head root balanceSource
      agree]

/-- From PQ the safety of the confirmed chain reads the votes of the previous source's core.

That source is the state of the previous epoch's observed justified checkpoint. -/
theorem isConfirmedChainSafe_withVotes (optimistic : OptimisticStore preset fork)
    (fcr : FastConfirmationStore) (head confirmedRoot : Root)
    (agree : ∀ source,
      store.getCheckpointState config fcr.previousEpochObservedJustifiedCheckpoint = .ok source →
      CoreVotesAgree pq store messages equivocators source) :
    (store.withVotes messages equivocators).isConfirmedChainSafe config optimistic fcr head
        confirmedRoot =
      store.isConfirmedChainSafe config optimistic fcr head confirmedRoot := by
  unfold isConfirmedChainSafe
  simp only [getCheckpointForBlock_withVotes, getCurrentStoreEpoch_withVotes,
    getAncestor_withVotes, getBlockEpoch_withVotes, block_withVotes, getAncestorRoots_withVotes,
    getCheckpointState_withVotes]
  cases sourceOk : store.getCheckpointState config fcr.previousEpochObservedJustifiedCheckpoint with
  | error e => simp only [bind, Except.bind]
  | ok source =>
    simp only [Except.map, bind, Except.bind, pure, Except.pure,
      isOneConfirmed_withVotes pq config store messages equivocators optimistic head source _
        (agree source sourceOk)]

/-- From PQ the honest support of the target reads the votes of the pulled-up head's core.

That state is the balance source of the support. -/
theorem computeHonestFfgSupportForCurrentTarget_withVotes (head : Root)
    (agree : ∀ state, store.getPulledUpHeadState config head = .ok state →
      CoreVotesAgree pq store messages equivocators state) :
    (store.withVotes messages equivocators).computeHonestFfgSupportForCurrentTarget config head =
      store.computeHonestFfgSupportForCurrentTarget config head := by
  unfold computeHonestFfgSupportForCurrentTarget
  simp only [getCurrentSlot_withVotes, getPulledUpHeadState_withVotes,
    computeCommitteeWeightBetweenSlots_withVotes,
    getCurrentTargetScore_withVotes pq config store messages equivocators head
      fun state stateOk => (agree state stateOk).1]
  cases stateOk : store.getPulledUpHeadState config head with
  | error e => simp [bind, Except.bind]
  | ok state =>
    simp only [bind, Except.bind,
      computeAdversarialWeight_withVotes pq config store messages equivocators head state _ _
        (agree state stateOk)]

/-- From PQ whether no conflicting checkpoint can be justified reads the pulled-up head's core. -/
theorem willNoConflictingCheckpointBeJustified_withVotes (head : Root)
    (agree : ∀ state, store.getPulledUpHeadState config head = .ok state →
      CoreVotesAgree pq store messages equivocators state) :
    (store.withVotes messages equivocators).willNoConflictingCheckpointBeJustified config head =
      store.willNoConflictingCheckpointBeJustified config head := by
  unfold willNoConflictingCheckpointBeJustified
  simp only [getCurrentTarget_withVotes, unrealizedJustifiedCheckpoint_withVotes,
    getPulledUpHeadState_withVotes,
    computeHonestFfgSupportForCurrentTarget_withVotes pq config store messages equivocators head
      agree]

/-- From PQ whether the current target will be justified reads the pulled-up head's core. -/
theorem willCurrentTargetBeJustified_withVotes (head : Root)
    (agree : ∀ state, store.getPulledUpHeadState config head = .ok state →
      CoreVotesAgree pq store messages equivocators state) :
    (store.withVotes messages equivocators).willCurrentTargetBeJustified config head =
      store.willCurrentTargetBeJustified config head := by
  unfold willCurrentTargetBeJustified
  simp only [getPulledUpHeadState_withVotes,
    computeHonestFfgSupportForCurrentTarget_withVotes pq config store messages equivocators head
      agree]

/-- From PQ the latest confirmed descendant reads the votes of two cores.

They are the current source's core and the pulled-up head's core. -/
theorem findLatestConfirmedDescendant_withVotes (optimistic : OptimisticStore preset fork)
    (fcr : FastConfirmationStore) (head latestConfirmedRoot : Root)
    (current : ∀ source,
      store.getCheckpointState config fcr.currentEpochObservedJustifiedCheckpoint = .ok source →
      CoreVotesAgree pq store messages equivocators source)
    (pulled : ∀ state, store.getPulledUpHeadState config head = .ok state →
      CoreVotesAgree pq store messages equivocators state) :
    (store.withVotes messages equivocators).findLatestConfirmedDescendant config optimistic fcr
        head latestConfirmedRoot =
      store.findLatestConfirmedDescendant config optimistic fcr head latestConfirmedRoot := by
  unfold findLatestConfirmedDescendant
  simp only [getCurrentStoreEpoch_withVotes, getCurrentSlot_withVotes, getBlockEpoch_withVotes,
    getVotingSource_withVotes, unrealizedJustification_withVotes, getAncestorRoots_withVotes,
    isAncestor_withVotes, getCheckpointState_withVotes,
    willNoConflictingCheckpointBeJustified_withVotes pq config store messages equivocators head
      pulled,
    willCurrentTargetBeJustified_withVotes pq config store messages equivocators head pulled]
  cases sourceOk : store.getCheckpointState config fcr.currentEpochObservedJustifiedCheckpoint with
  | error e => simp only [bind, Except.bind]
  | ok source =>
    simp only [Except.map, bind, Except.bind, pure, Except.pure,
      isOneConfirmed_withVotes pq config store messages equivocators optimistic head source _
        (current source sourceOk)]

/-- From PQ the latest confirmed block reads the votes of three cores.

They are the current source's core and the pulled-up head's core.

At the start of an epoch they also include the previous source's core. -/
theorem getLatestConfirmed_withVotes (optimistic : OptimisticStore preset fork)
    (fcr : FastConfirmationStore) (head : Root)
    (current : ∀ source,
      store.getCheckpointState config fcr.currentEpochObservedJustifiedCheckpoint = .ok source →
      CoreVotesAgree pq store messages equivocators source)
    (previous : ∀ slot, store.getCurrentSlot config = .ok slot →
      isStartSlotAtEpoch preset slot = .ok true → ∀ source,
      store.getCheckpointState config fcr.previousEpochObservedJustifiedCheckpoint = .ok source →
      CoreVotesAgree pq store messages equivocators source)
    (pulled : ∀ state, store.getPulledUpHeadState config head = .ok state →
      CoreVotesAgree pq store messages equivocators state) :
    (store.withVotes messages equivocators).getLatestConfirmed config optimistic fcr head =
      store.getLatestConfirmed config optimistic fcr head := by
  unfold getLatestConfirmed
  simp only [getCurrentStoreEpoch_withVotes, getCurrentSlot_withVotes, getBlockEpoch_withVotes,
    isAncestor_withVotes, block_withVotes, finalizedCheckpoint_withVotes,
    unrealizedJustification_withVotes,
    findLatestConfirmedDescendant_withVotes pq config store messages equivocators optimistic fcr
      head _ current pulled]
  cases slotOk : store.getCurrentSlot config with
  | error e => simp [bind, Except.bind]
  | ok slot =>
    cases startOk : isStartSlotAtEpoch preset slot with
    | error e => simp [bind, Except.bind, startOk]
    | ok start =>
      cases start with
      | false => simp [bind, Except.bind, startOk]
      | true =>
        simp only [bind, Except.bind, startOk,
          isConfirmedChainSafe_withVotes pq config store messages equivocators optimistic fcr
            head _ (previous slot slotOk startOk)]

end FixedHead

/-! ## The whole slot reads the votes of four cores -/

/-- From PQ fast confirmation reads the latest messages and equivocations of four cores only.

The cores are those of four states:

- the state of the justified checkpoint, which the head reads;
- the state of the current epoch's observed justified checkpoint, after the update;
- the state of the previous epoch's observed justified checkpoint, read at an epoch's start;
- the head's state pulled up to the current epoch.

The head reads the justified core as `getHead_withVotes` states.

On each other core the latest messages agree at unslashed members, and equivocations at all.

The premise on the pulled-up head's core is asked on every path, whether or not the path reads it.

So its necessity on each path is not claimed. -/
theorem onFastConfirmation_withVotes (pq : .pq ≤ fork) (config : Config)
    (store : Store preset fork) (messages : Std.TreeMap ValidatorIndex (LatestMessage fork))
    (equivocators : List ValidatorIndex) (optimistic : OptimisticStore preset fork)
    (fcr : FastConfirmationStore)
    (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators)
    (others : ∀ head updated, store.getHead config = .ok head →
      store.updateFastConfirmationVariables config fcr head.root = .ok updated →
      (∀ source, store.getCheckpointState config
          updated.currentEpochObservedJustifiedCheckpoint = .ok source →
        CoreVotesAgree pq store messages equivocators source) ∧
      (∀ slot, store.getCurrentSlot config = .ok slot →
        isStartSlotAtEpoch preset slot = .ok true → ∀ source, store.getCheckpointState config
          updated.previousEpochObservedJustifiedCheckpoint = .ok source →
        CoreVotesAgree pq store messages equivocators source) ∧
      (∀ state, store.getPulledUpHeadState config head.root = .ok state →
        CoreVotesAgree pq store messages equivocators state)) :
    (store.withVotes messages equivocators).onFastConfirmation config optimistic fcr =
      store.onFastConfirmation config optimistic fcr := by
  unfold onFastConfirmation
  rw [getHead_withVotes pq config store messages equivocators votes boost]
  cases headOk : store.getHead config with
  | error e => simp only [bind, Except.bind]
  | ok head =>
    simp only [bind, Except.bind, updateFastConfirmationVariables_withVotes]
    cases updatedOk : store.updateFastConfirmationVariables config fcr head.root with
    | error e => simp only
    | ok updated =>
      obtain ⟨current, previous, pulled⟩ := others head updated headOk updatedOk
      simp only [getLatestConfirmed_withVotes pq config store messages equivocators optimistic
        updated head.root current previous pulled]

end Store

end EthLib.Consensus
