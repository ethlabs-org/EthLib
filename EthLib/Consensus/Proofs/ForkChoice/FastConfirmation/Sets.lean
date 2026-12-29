module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Indicators
public import EthLib.Consensus.Proofs.ForkChoice.Supporters

/-!
# Proofs: the sets of validators behind the numbers of the fast confirmation rule

The fast confirmation rule of [arXiv 2405.00549v4][fcr] compares numbers that the store computes.

Its proof reasons about sets of validators: the supporters of a block, the equivocators, and `W`.

Here `W` is a set of validators whose stake the store's weight of a range of slots covers.

This file builds each set from the store and shows that its stake is the store's number.

No theorem relates the vote that the store holds for an honest voter to its last vote.

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice

variable {preset : Preset} {fork : Fork}

namespace Store

/-- The members of some committees that count in the active stake of a source of balances.

Before PQ a member counts when it is active in the epoch of the source.

From PQ it counts when it attests there, as the store reads it. -/
def activeMembers (balanceSource : BeaconState preset fork)
    (participants : Std.TreeSet ValidatorIndex) : Finset ValidatorIndex :=
  participants.toList.toFinset.filter fun v =>
    (balanceSource.validators.data[v.toNat]?.map
      (isAttestingAtFork balanceSource v · (getCurrentEpoch balanceSource))).getD false

/-- A validator is an active member of some committees when it is one of them, held by the source.

It must count in the active stake there, in the epoch of that source. -/
theorem mem_activeMembers {balanceSource : BeaconState preset fork}
    {participants : Std.TreeSet ValidatorIndex} {v : ValidatorIndex} :
    v ∈ activeMembers balanceSource participants ↔ v ∈ participants ∧ ∃ validator,
      balanceSource.validators.data[v.toNat]? = some validator ∧
        isAttestingAtFork balanceSource v validator (getCurrentEpoch balanceSource) = true := by
  rw [activeMembers, Finset.mem_filter, List.mem_toFinset, Std.TreeSet.mem_toList]
  refine and_congr_right fun _ => ?_
  cases found : balanceSource.validators.data[v.toNat]? <;> simp

/-- A successful sum read the weight of each item. -/
private theorem weight_ok_of_sumGwei {α : Type} {items : List α}
    {weight : α → Except ForkChoiceError Gwei} {total : Gwei}
    (summed : sumGwei items weight = .ok total) :
    ∀ item ∈ items, ∃ value, weight item = .ok value := by
  unfold sumGwei at summed
  obtain ⟨sum, sumOk, -⟩ := bind_ok_iff.mp summed
  exact foldlM_forall_of_ok (P := fun item => ∃ value, weight item = .ok value)
    (fun _ _ _ stepOk => by
      obtain ⟨value, valueOk, -⟩ := bind_ok_iff.mp stepOk
      exact ⟨value, valueOk⟩) _ _ _ sumOk

/-- The members of some committees that the store counts in a source of balances.

Before PQ they are the active members.

From PQ they are the members that the source holds and that are voters of fork choice there.

From PQ they are none when the read of the voters fails. -/
def countedMembers (balanceSource : BeaconState preset fork)
    (participants : Std.TreeSet ValidatorIndex) : Finset ValidatorIndex :=
  if pq : .pq ≤ fork then
    match getForkChoiceIndices balanceSource pq with
    | .ok indices => participants.toList.toFinset.filter fun v =>
        v ∈ indices ∧ (balanceSource.validators.data[v.toNat]?).isSome
    | .error _ => ∅
  else activeMembers balanceSource participants

/-- A member is counted exactly when the source holds it and two more conditions hold.

The two conditions: before PQ it is active there, and from PQ it is a voter of fork choice there. -/
theorem mem_countedMembers
    {balanceSource : BeaconState preset fork} {participants : Std.TreeSet ValidatorIndex}
    {v : ValidatorIndex} :
    v ∈ countedMembers balanceSource participants ↔ v ∈ participants ∧
      (∃ validator, balanceSource.validators.data[v.toNat]? = some validator ∧
        (fork < .pq →
          isAttestingAtFork balanceSource v validator (getCurrentEpoch balanceSource) = true)) ∧
      ∀ pq : .pq ≤ fork, ∃ indices,
        getForkChoiceIndices balanceSource pq = .ok indices ∧ v ∈ indices := by
  unfold countedMembers
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceDIte]
    have notBefore : ¬ fork < .pq := Nat.not_lt_of_le pq
    cases read : getForkChoiceIndices balanceSource pq with
    | error e => simp [read]
    | ok indices =>
      simp only [Finset.mem_filter, List.mem_toFinset, Std.TreeSet.mem_toList, notBefore,
        false_imp_iff, and_true, Option.isSome_iff_exists]
      constructor
      · rintro ⟨inside, voter, held⟩
        exact ⟨inside, held, fun _ => ⟨indices, read, voter⟩⟩
      · rintro ⟨inside, held, voter⟩
        obtain ⟨indices', read', voter'⟩ := voter trivial
        rw [read, Except.ok.injEq] at read'
        exact ⟨inside, read' ▸ voter', held⟩
  · have before : fork < .pq := Nat.lt_of_not_le pq
    simp only [pq, ↓reduceDIte, mem_activeMembers, before, true_implies]
    exact ⟨fun ⟨inside, active⟩ => ⟨inside, active, fun impossible => impossible.elim⟩,
      fun ⟨inside, active, _⟩ => ⟨inside, active⟩⟩

/-- Take the case that from PQ the voters of fork choice attest in the epoch of the source.

Then a counted member is an active member. -/
theorem countedMembers_subset_activeMembers
    {balanceSource : BeaconState preset fork} {participants : Std.TreeSet ValidatorIndex} :
    countedMembers balanceSource participants ⊆
      activeMembers balanceSource participants := by
  intro v member
  obtain ⟨inside, ⟨validator, found, active⟩, voter⟩ := mem_countedMembers.mp member
  refine mem_activeMembers.mpr ⟨inside, validator, found, ?_⟩
  by_cases pq : Fork.pq ≤ fork
  · obtain ⟨indices, read, listed⟩ := voter pq
    exact attesting_of_mem_getForkChoiceIndices read listed validator
  · exact active (Nat.lt_of_not_le pq)

/-- Take the case that from PQ the voters of fork choice attest in the state's epoch.

Then a supporter of a node is held by the state, and counts in its active stake. -/
private theorem activeAtFork_of_mem_supportersOf {store : Store preset fork}
    {state : BeaconState preset fork} {node : ForkChoiceNode} {v : ValidatorIndex}
    (indexable : state.RegistryIndexable)
    (member : v ∈ store.supportersOf state node) :
    ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      isAttestingAtFork state v validator (getCurrentEpoch state) = true :=
  attesting_of_mem_supportersOf indexable member

variable (store : Store preset fork)

/-- The known equivocators among the members of some committees.

They are those that the store counts in a source of balances:

active before PQ, and from PQ voters of fork choice there. -/
def equivocatorsOf (balanceSource : BeaconState preset fork)
    (participants : Std.TreeSet ValidatorIndex) : Finset ValidatorIndex :=
  (countedMembers balanceSource participants).filter (· ∈ store.equivocatingIndices)

variable {store}

/-- The store's weight of the known equivocators of some committees is their stake, at every fork.

A validator weighs its effective balance in the source of balances. -/
theorem stake_equivocatorsOf {balanceSource : BeaconState preset fork}
    {participants : Std.TreeSet ValidatorIndex} {score : Gwei}
    (computed : store.getEquivocationScoreOf balanceSource participants = .ok score) :
    stake (fun v => balanceAt balanceSource v.toNat)
      (store.equivocatorsOf balanceSource participants) = score.toNat := by
  -- The store sums the effective balances of a list of the counted equivocators.
  obtain ⟨active, summed, members, distinct⟩ : ∃ active : List ValidatorIndex,
      sumGwei active (fun index =>
        (do return (← validatorAt balanceSource index).effectiveBalance :
          Except ForkChoiceError Gwei)) = .ok score ∧
      active.toFinset = store.equivocatorsOf balanceSource participants ∧
      active.Nodup := by
    by_cases pq : Fork.pq ≤ fork
    · -- From PQ the equivocators of the committees that are voters of fork choice.
      simp only [getEquivocationScoreOf, pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at computed
      obtain ⟨indices, indicesOk, _, rfl, summed⟩ := computed
      refine ⟨_, summed, ?_, (List.filter_sublist.trans List.filter_sublist).nodup
        (Std.TreeSet.distinct_toList.imp Std.ReflCmp.ne_of_cmp_ne_eq)⟩
      ext v
      simp only [List.mem_toFinset, equivocatorsOf, Finset.mem_filter, countedMembers, pq,
        ↓reduceDIte, indicesOk, List.mem_filter, Std.TreeSet.mem_toList, List.contains_iff_mem,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨inside, equivocating⟩, voter⟩
        -- The sum read the validator, so the source holds it.
        obtain ⟨value, valueOk⟩ := weight_ok_of_sumGwei summed v
          (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Std.TreeSet.mem_toList.mpr inside,
            by simpa using equivocating⟩, by simpa using voter⟩)
        simp only [bind_ok_iff] at valueOk
        obtain ⟨validator, found, -⟩ := valueOk
        exact ⟨⟨inside, voter, by simp [validatorAt_ok_iff.mp found]⟩, equivocating⟩
      · rintro ⟨⟨inside, voter, -⟩, equivocating⟩
        exact ⟨⟨inside, equivocating⟩, voter⟩
    · have before : fork < .pq := Nat.lt_of_not_le pq
      simp only [getEquivocationScoreOf, pq, ↓reduceDIte, bind_ok_iff] at computed
      obtain ⟨active, activeOk, summed⟩ := computed
      refine ⟨active, summed, ?_, ((sublist_of_filterM_ok activeOk).trans
        List.filter_sublist).nodup (Std.TreeSet.distinct_toList.imp Std.ReflCmp.ne_of_cmp_ne_eq)⟩
      -- Before PQ the filter keeps the known equivocators of the committees that are active.
      ext v
      simp only [List.mem_toFinset, equivocatorsOf, Finset.mem_filter, countedMembers, pq,
        ↓reduceDIte, mem_activeMembers]
      constructor
      · intro member
        have kept := mem_of_filterM_ok activeOk member
        have passes := passes_of_mem_filterM_ok activeOk member
        simp only [List.mem_filter, decide_eq_true_eq] at kept
        exact ⟨⟨Std.TreeSet.mem_toList.mp kept.1, exists_attesting_of_attestsIn before passes⟩,
          kept.2⟩
      · rintro ⟨⟨inside, validator, found, attesting⟩, equivocating⟩
        exact mem_filterM_ok_of_test activeOk
          (List.mem_filter.mpr ⟨Std.TreeSet.mem_toList.mpr inside, by simpa using equivocating⟩)
          (attestsIn_of_attesting found attesting)
  rw [← members, stake, List.sum_toFinset _ distinct]
  exact (toNat_eq_of_sumGwei summed fun _ _ _ valueOk =>
    toNat_eq_balanceAt_of_effectiveBalance valueOk).symm

/-- The store's equivocation score of a range of slots is the stake of known equivocators.

They are the known equivocators of the committees that the store reads for the range.

These supply the equivocator term of arXiv 2405.00549v4, Definition 5. -/
theorem exists_stake_equivocatorsOf_of_getEquivocationScore {head : Root}
    {balanceSource : BeaconState preset fork} {startSlot endSlot : Slot} {score : Gwei}
    (computed :
      store.getEquivocationScore config head balanceSource startSlot endSlot = .ok score) :
    ∃ participants,
      store.getCommitteesBetweenSlots config head startSlot endSlot = .ok participants ∧
        stake (fun v => balanceAt balanceSource v.toNat)
          (store.equivocatorsOf balanceSource participants) = score.toNat := by
  simp only [getEquivocationScore, bind_ok_iff] at computed
  obtain ⟨participants, participantsOk, scoreOk⟩ := computed
  exact ⟨participants, participantsOk, stake_equivocatorsOf scoreOk⟩

/-- Take the case that from PQ the voters of fork choice attest in the epoch of the source.

Then the known equivocators of some committees are among their active members. -/
theorem equivocatorsOf_subset_activeMembers {balanceSource : BeaconState preset fork}
    {participants : Std.TreeSet ValidatorIndex} :
    store.equivocatorsOf balanceSource participants ⊆
      activeMembers balanceSource participants :=
  (Finset.filter_subset _ _).trans (countedMembers_subset_activeMembers)

/-- No known equivocator supports a node. -/
theorem disjoint_supportersOf_equivocatorsOf {state balanceSource : BeaconState preset fork}
    {node : ForkChoiceNode} {participants : Std.TreeSet ValidatorIndex} :
    Disjoint (store.supportersOf state node)
      (store.equivocatorsOf balanceSource participants) := by
  refine Finset.disjoint_left.mpr fun v supporter equivocator => ?_
  have known : store.equivocatingIndices.contains v = true := by
    simpa using (Finset.mem_filter.mp equivocator).2
  obtain ⟨-, -, -, honest, -⟩ :=
    store.exists_of_voteCountsFor (store.voteCountsFor_of_mem_supportersOf supporter)
  rw [honest] at known
  exact absurd known (by simp)

variable {config : Config} {optimistic : OptimisticStore preset fork}

/-- With aligned effective balances, each stake is a whole number of 100 Gwei.

An increment must be a whole number of 100 Gwei.

This controls the rounded Byzantine share for arXiv 2405.00549v4, Definition 5. -/
private theorem balanceAt_mod_of_aligned {balanceSource : BeaconState preset fork}
    (aligned : EffectiveBalancesAligned balanceSource)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0) (index : ℕ) :
    balanceAt balanceSource index % 100 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_balanceAt_of_aligned aligned (Nat.dvd_of_mod_eq_zero increment) _)

/-- The threshold proof needs the equivocators of the actual range to lie in `W`. -/
private theorem honest_supporters_of_weighed {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {W : Finset ValidatorIndex} {head root : Root}
    {balanceSource : BeaconState preset fork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- Each position of the registry of the source of balances must fit a 64-bit index.
    (indexable : balanceSource.RegistryIndexable)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, with no underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The store weighs the committees of slots `firstSlot` to `lastSlot` at `maximumSupport`.
    (maximumOk :
      store.computeCommitteeWeightBetweenSlots config head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The store's adversarial weight of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- Slots `startSlot` to `lastSlot` must have the block's adversary, as the rule's range has.
    (rangeOk : store.computeAdversarialWeight config head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The rule confirms the block, with the votes of the tally of the source, as its handler does.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes balanceSource) root = .ok true)
    -- `W` must hold each supporter.
    (supportersIn : store.supportersOf balanceSource { root } ⊆ W)
    -- The store's weight of the range must cover the stake of `W`.
    (weighed : ∀ weight,
      store.computeCommitteeWeightBetweenSlots config head balanceSource startSlot lastSlot =
        .ok weight →
        stake (fun v => balanceAt balanceSource v.toNat) W ≤ weight.toNat)
    -- Each effective balance of the source must be a whole number of increments.
    (aligned :
      -- The rule's source, a justified checkpoint state, has it when reachable with whole maxima.
      EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- The Byzantine validators, those outside `J`, hold at most β of the stake of `W`.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat) W J
      -- Here β is the threshold of the configuration, in percent.
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100)
    -- `W` must hold the known equivocators of the committees of the range.
    (equivocatorsIn : ∀ participants,
      store.getCommitteesBetweenSlots config head startSlot lastSlot = .ok participants →
        store.equivocatorsOf balanceSource participants ⊆ W) :
    -- The committee weight since the parent, plus the boost, is the store's `Φ`.
    maximumSupport.toNat + proposerScore.toNat <
      -- The discount is taken off `Φ` by adding it to this side, so that nothing truncates.
      discount.toNat +
        -- Twice the stake is added, a validator weighing its effective balance in the source.
        2 * stake (fun v => balanceAt balanceSource v.toNat)
          -- The set holds the block's supporters in `J`, as the tally of the source counts them.
          {v ∈ store.supportersOf balanceSource { root } | v ∈ J} := by
  -- The store reads the support, the threshold, the weight and the equivocators.
  obtain ⟨support, threshold, supportOk, thresholdOk, -⟩ :=
    exists_threshold_lt_of_isOneConfirmed confirmed
  obtain ⟨weight, equivocation, weightOk, equivocationOk⟩ := computeAdversarialWeight_eq_ok rangeOk
  obtain ⟨participants, participantsOk, equivocators⟩ :=
    exists_stake_equivocatorsOf_of_getEquivocationScore equivocationOk
  -- Each effective balance is a whole number of increments, so of 100 Gwei.
  have whole : ∀ v ∈ W, balanceAt balanceSource v.toNat % 100 = 0 := fun v _ =>
    balanceAt_mod_of_aligned aligned increment _
  exact lt_two_mul_honest_support_of_isOneConfirmed slotOk blockOk parentOk boostOk firstOk lastOk
    maximumOk discountOk adversaryOk rangeOk weightOk equivocationOk thresholdOk
    -- A supporter of a node counts in a state, and its vote counts for the node.
    --
    -- The supporters' stake is the store's votes for the node, at every fork.
    supportOk confirmed (stake_supportersOf indexable supportOk)
    equivocators supportersIn
    (equivocatorsIn participants participantsOk)
    (weighed weight weightOk) whole disjoint_supportersOf_equivocatorsOf
    (fun v member => dishonest v (Finset.mem_filter.mp member).2) byzantine

/-- Lemmas 4 and 3 for a confirmed block, with any set `W` whose stake the store's weight covers. -/
theorem lt_two_mul_honest_supportersOf_of_weighed {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {W : Finset ValidatorIndex} {head root : Root}
    {balanceSource : BeaconState preset fork} {currentSlot firstSlot lastSlot startSlot : Slot}
    {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- The registry positions of the balance source fit 64-bit indices.
    (indexable : balanceSource.RegistryIndexable)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The parent of `block` is `parentBlock`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer score of the balance source is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The slot after that of the parent is `firstSlot`.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committee weight from `firstSlot` to `lastSlot` is `maximumSupport`.
    (maximumOk : store.computeCommitteeWeightBetweenSlots config head balanceSource firstSlot
      lastSlot = .ok maximumSupport)
    -- The support discount for the empty slots before the block is `discount`.
    (discountOk : store.computeEmptySlotSupportDiscount config head balanceSource root =
      .ok discount)
    -- The adversarial weight of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- That is also the adversarial weight from `startSlot` to `lastSlot`.
    (rangeOk : store.computeAdversarialWeight config head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The block is one-confirmed, with the tally of the balance source.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes balanceSource) root = .ok true)
    -- The set `W` has each supporter of the pending node of `root`.
    (supportersIn : store.supportersOf balanceSource ⟨root, .pending⟩ ⊆ W)
    -- The set `W` has each active member of the committees from `startSlot` to `lastSlot`.
    (membersIn : ∀ participants,
      store.getCommitteesBetweenSlots config head startSlot lastSlot = .ok participants →
        activeMembers balanceSource participants ⊆ W)
    -- The committee weight of those slots is at least the stake of `W`.
    (weighed : ∀ weight, store.computeCommitteeWeightBetweenSlots config head balanceSource
      startSlot lastSlot = .ok weight →
      stake (fun v => balanceAt balanceSource v.toNat) W ≤ weight.toNat)
    -- Each effective balance of the source is a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- The increment is a multiple of 100 Gwei.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No equivocating validator of the store is in `J`.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- The part of `W` outside `J` holds at most the Byzantine threshold, a percentage of its stake.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat) W J
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The maximum support plus the proposer score is less than the sum below.
    maximumSupport.toNat + proposerScore.toNat <
      -- The sum is the discount plus twice a stake.
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        -- The stake is that of the supporters of the pending node of `root` in `J`.
        {v ∈ store.supportersOf balanceSource ⟨root, .pending⟩ | v ∈ J} := by
  apply honest_supporters_of_weighed indexable slotOk blockOk parentOk boostOk firstOk lastOk
    maximumOk discountOk adversaryOk rangeOk confirmed supportersIn weighed aligned increment
    dishonest byzantine
  exact fun participants read => (equivocatorsOf_subset_activeMembers).trans
    (membersIn participants read)

/-- Lemmas 4 and 3 of arXiv 2405.00549v4 on the members counted by this store. -/
theorem lt_two_mul_honest_supportersOf_of_counted {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {participants : Std.TreeSet ValidatorIndex}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- The registry positions of the balance source fit 64-bit indices.
    (indexable : balanceSource.RegistryIndexable)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The parent of `block` is `parentBlock`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer score of the balance source is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The slot after that of the parent is `firstSlot`.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The committee weight from `firstSlot` to `lastSlot` is `maximumSupport`.
    (maximumOk : store.computeCommitteeWeightBetweenSlots config head balanceSource firstSlot
      lastSlot = .ok maximumSupport)
    -- The support discount for the empty slots before the block is `discount`.
    (discountOk : store.computeEmptySlotSupportDiscount config head balanceSource root =
      .ok discount)
    -- The adversarial weight of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- That is also the adversarial weight from `startSlot` to `lastSlot`.
    (rangeOk : store.computeAdversarialWeight config head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The members of the committees from `startSlot` to `lastSlot` are `participants`.
    (participantsOk : store.getCommitteesBetweenSlots config head startSlot lastSlot =
      .ok participants)
    -- The block is one-confirmed, with the tally of the balance source.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes balanceSource) root = .ok true)
    -- Each supporter of the pending node of `root` is one of these members.
    (supportersIn : ∀ v ∈ store.supportersOf balanceSource ⟨root, .pending⟩,
      v ∈ participants)
    -- Each effective balance of the source is a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- The increment is a multiple of 100 Gwei.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No equivocating validator of the store is in `J`.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- The counted members outside `J` hold at most the Byzantine threshold, a stake percentage.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
      (countedMembers balanceSource participants) J
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The maximum support plus the proposer score is less than the sum below.
    maximumSupport.toNat + proposerScore.toNat <
      -- The sum is the discount plus twice a stake.
      discount.toNat + 2 * stake (fun v => balanceAt balanceSource v.toNat)
        -- The stake is that of the supporters of the pending node of `root` in `J`.
        {v ∈ store.supportersOf balanceSource ⟨root, .pending⟩ | v ∈ J} := by
  refine honest_supporters_of_weighed indexable slotOk blockOk parentOk boostOk firstOk lastOk
    maximumOk discountOk adversaryOk rangeOk confirmed ?_ ?_ aligned increment dishonest
    byzantine ?_
  · intro v member
    refine mem_countedMembers.mpr ⟨supportersIn v member, ?_⟩
    obtain ⟨balances, read, listed, -⟩ := mem_supportersOf member
    rcases forkChoiceBalances_ok_cases read with ⟨early, rfl⟩ | ⟨pq, indices, ok, rfl⟩
    · obtain ⟨val, held, -, active⟩ := mem_unslashedBalancesOf indexable listed
      exact ⟨⟨val, held, fun _ => by simpa [isAttestingAtFork, early] using active⟩,
        fun pq => (early pq).elim⟩
    · obtain ⟨val, held, -, voter⟩ := mem_unslashedBalancesOf indexable listed
      exact ⟨⟨val, held, fun early => (Nat.not_lt_of_le pq early).elim⟩,
        fun _ => ⟨indices, ok, voter⟩⟩
  · intro weight weightOk
    apply stake_le_computeCommitteeWeightBetweenSlots_of_reads weightOk
    intro v member
    obtain ⟨inside, ⟨val, held, early⟩, voter⟩ := mem_countedMembers.mp member
    refine ⟨fun _ ok => (Except.ok.inj (participantsOk.symm.trans ok)) ▸ inside,
      val, held, early, fun pq indices read => ?_⟩
    obtain ⟨_, ok, mem⟩ := voter pq
    exact (Except.ok.inj (ok.symm.trans read)) ▸ mem
  · intro found ok
    obtain rfl := Except.ok.inj (participantsOk.symm.trans ok)
    exact Finset.filter_subset _ _

/-- Lemmas 4 and 3 for a confirmed block, with `W` the active committee members of a range. -/
theorem lt_two_mul_honest_supportersOf_of_isOneConfirmed {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {participants : Std.TreeSet ValidatorIndex}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- Each position of the registry of the source of balances must fit a 64-bit index.
    (indexable : balanceSource.RegistryIndexable)
    -- At PQ the current core covers the active members of these committees.
    (cover : Store.ForkChoiceVotersCover balanceSource
      (Store.activeMembers balanceSource participants))
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, with no underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The store weighs the committees of slots `firstSlot` to `lastSlot` at `maximumSupport`.
    (maximumOk :
      store.computeCommitteeWeightBetweenSlots config head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The store's adversarial weight of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- Slots `startSlot` to `lastSlot` must have the block's adversary, as the rule's range has.
    (rangeOk : store.computeAdversarialWeight config head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The members of the committees of the slots from `startSlot` to `lastSlot` are `participants`.
    (participantsOk :
      store.getCommitteesBetweenSlots config head startSlot lastSlot = .ok participants)
    -- The rule confirms the block, with the votes of the tally of the source, as its handler does.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes balanceSource) root = .ok true)
    -- Each supporter must be a member of the committees of the range.
    (supportersIn :
      -- This covers each supporter of the block's pending node in the tally of the source.
      ∀ v ∈ store.supportersOf balanceSource { root },
        -- It is in the head's committees, as in its target's when the head descends from the block.
        v ∈ participants)
    -- Each effective balance of the source must be a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- The Byzantine validators, outside `J`, hold at most β of the stake of `W`, Assumption 2.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
      -- `W` holds the committee members active in the source, the usual `W` of Section 2.1.
      (activeMembers balanceSource participants) J
      -- Here β is the threshold of the configuration, in percent.
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The committee weight since the parent, plus the boost, is the store's `Φ`.
    maximumSupport.toNat + proposerScore.toNat <
      -- The discount is taken off `Φ` by adding it to this side, so that nothing truncates.
      discount.toNat +
        -- Twice the stake is added, a validator weighing its effective balance in the source.
        2 * stake (fun v => balanceAt balanceSource v.toNat)
          -- The set holds the block's supporters in `J`, as the tally of the source counts them.
          {v ∈ store.supportersOf balanceSource { root } | v ∈ J} := by
  refine lt_two_mul_honest_supportersOf_of_weighed indexable slotOk blockOk parentOk boostOk firstOk
    lastOk maximumOk discountOk adversaryOk rangeOk confirmed
    (fun v member => mem_activeMembers.mpr
      ⟨supportersIn v member, activeAtFork_of_mem_supportersOf indexable member⟩)
    (fun found foundOk => ?_)
    (fun weight weightOk =>
      stake_le_computeCommitteeWeightBetweenSlots cover participantsOk weightOk
      fun v member => mem_activeMembers.mp member) aligned increment dishonest byzantine
  rw [participantsOk, Except.ok.injEq] at foundOk
  exact foundOk ▸ Finset.Subset.refl _

/-- Lemmas 4 and 3 for a confirmed block whose range of the adversary holds a whole epoch. -/
theorem lt_two_mul_honest_supportersOf_of_covered {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {head root : Root} {balanceSource : BeaconState preset fork}
    {currentSlot firstSlot lastSlot startSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {proposerScore maximumSupport discount adversary : Gwei}
    -- Each position of the registry of the source of balances must fit a 64-bit index.
    (indexable : balanceSource.RegistryIndexable)
    -- Before PQ: from PQ the store weighs no range by the total active balance.
    (before : fork < .pq)
    -- The current slot of the store is `currentSlot`.
    (slotOk : store.getCurrentSlot config = .ok currentSlot)
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The proposer boost from the source of balances is `proposerScore`.
    (boostOk : computeProposerScore config balanceSource = .ok proposerScore)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the current slot is `lastSlot`, with no underflow.
    (lastOk : subChecked currentSlot 1 = .ok lastSlot)
    -- The store weighs the committees of slots `firstSlot` to `lastSlot` at `maximumSupport`.
    (maximumOk :
      store.computeCommitteeWeightBetweenSlots config head balanceSource firstSlot lastSlot =
      .ok maximumSupport)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- The store's adversarial weight of the block is `adversary`.
    (adversaryOk : store.getAdversarialWeight config head balanceSource root = .ok adversary)
    -- Slots `startSlot` to `lastSlot` must have the block's adversary, as the rule's range has.
    (rangeOk : store.computeAdversarialWeight config head balanceSource startSlot lastSlot =
      .ok adversary)
    -- The range holds a whole epoch, so the store weighs it by the source's total active balance.
    (covered : isFullValidatorSetCovered preset startSlot lastSlot = .ok true)
    -- The rule confirms the block, with the votes of the tally of the source, as its handler does.
    (confirmed : store.isOneConfirmed config optimistic head balanceSource
      (store.tallyVotes balanceSource) root = .ok true)
    -- Each effective balance of the source must be a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- Byzantine validators hold at most β of `W`'s stake; the tally counts departed members too.
    (byzantine : ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
      -- `W` is the source's active set; with static validators, it is Assumption 2's set.
      (getActiveValidatorIndices balanceSource (getCurrentEpoch balanceSource)).toFinset
      -- `J` is the honest set; with departed members outside it, this bound implies Assumption 2.
      J
      -- Here β is the threshold of the configuration, in percent.
      config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The committee weight since the parent, plus the boost, is the store's `Φ`.
    maximumSupport.toNat + proposerScore.toNat <
      -- The discount is taken off `Φ` by adding it to this side, so that nothing truncates.
      discount.toNat +
        -- Twice the stake is added, a validator weighing its effective balance in the source.
        2 * stake (fun v => balanceAt balanceSource v.toNat)
          -- The set holds the block's supporters in `J`, as the tally of the source counts them.
          {v ∈ store.supportersOf balanceSource { root } | v ∈ J} :=
  lt_two_mul_honest_supportersOf_of_weighed indexable slotOk blockOk parentOk boostOk firstOk lastOk
    maximumOk discountOk adversaryOk rangeOk confirmed
    (fun _ member => List.mem_toFinset.mpr (by
      obtain ⟨_, found, active⟩ :=
        activeAtFork_of_mem_supportersOf indexable member
      exact mem_getActiveValidatorIndices_of_attesting found active))
    (fun _ _ _ member => List.mem_toFinset.mpr (by
      obtain ⟨-, _, found, active⟩ := mem_activeMembers.mp member
      exact mem_getActiveValidatorIndices_of_attesting found active))
    (fun _ weightOk => stake_le_computeCommitteeWeightBetweenSlots_of_covered before covered
      weightOk)
    aligned increment dishonest byzantine

variable (store) in
/-- The voters for the parent of a block among the members of some committees.

A voter is a member whose vote the store's discount of the block counts.

This set differs from the supporters of the parent that Lemmas 4 and 3 count.

These voters supply the discount of arXiv 2405.00549v4, Definition 5. -/
def parentVotersOf (balanceSource : BeaconState preset fork)
    (participants : Std.TreeSet ValidatorIndex) (block parentBlock : BeaconBlock preset fork) :
    Finset ValidatorIndex :=
  (countedMembers balanceSource participants).filter fun v =>
    -- The source of balances holds it, not slashed, and the store counts it there.
    --
    -- The store does not know it to equivocate.
    balanceSource.validators.data[v.toNat]?.any (!·.slashed) ∧ v ∉ store.equivocatingIndices ∧
      -- Its latest message supports a node of the parent itself, not a descendant of one.
      --
      -- That node is the parent's pending node, or the node of the parent that the block builds on.
      --
      -- Before Gloas the two are the same node.
      --
      -- The supporters of a node also hold the validators that vote for its descendants.
      store.latestMessages[v]?.any fun message =>
        (store.getSupportedNode message).toOption.any
          (· ∈ [{ root := block.parentRoot },
            { root := block.parentRoot, payloadStatus := parentPayloadStatus block parentBlock }])

/-- Membership in the voters for a parent of arXiv 2405.00549v4, Definition 5. -/
theorem mem_parentVotersOf {balanceSource : BeaconState preset fork}
    {participants : Std.TreeSet ValidatorIndex} {block parentBlock : BeaconBlock preset fork}
    {v : ValidatorIndex} :
    -- A validator is such a voter exactly when the four conditions below hold.
    v ∈ store.parentVotersOf balanceSource participants block parentBlock ↔
      -- The validator is a member of the committees.
      v ∈ participants ∧
      -- The source holds it, not slashed, and the store counts it there.
      --
      -- Before PQ it is active in the epoch of that source.
      --
      -- From PQ it is a voter of fork choice there.
      (∃ validator, balanceSource.validators.data[v.toNat]? = some validator ∧
        validator.slashed = false ∧
        (fork < .pq →
          isAttestingAtFork balanceSource v validator (getCurrentEpoch balanceSource) = true) ∧
        ∀ pq : .pq ≤ fork, ∃ indices,
          getForkChoiceIndices balanceSource pq = .ok indices ∧ v ∈ indices) ∧
      -- The store does not know it to equivocate.
      v ∉ store.equivocatingIndices ∧
      -- Its latest message supports the parent's pending node, or the node the block builds on.
      ∃ message supported, store.latestMessages[v]? = some message ∧
        store.getSupportedNode message = .ok supported ∧
        (supported = { root := block.parentRoot } ∨
          supported =
            { root := block.parentRoot
              payloadStatus := parentPayloadStatus block parentBlock }) := by
  rw [parentVotersOf, Finset.mem_filter, mem_countedMembers]
  have supports : (store.latestMessages[v]?.any fun message =>
      (store.getSupportedNode message).toOption.any
        (· ∈ [⟨block.parentRoot, .pending⟩,
          ⟨block.parentRoot, parentPayloadStatus block parentBlock⟩])) = true ↔
      ∃ message supported, store.latestMessages[v]? = some message ∧
        store.getSupportedNode message = .ok supported ∧
        (supported = ⟨block.parentRoot, .pending⟩ ∨
          supported = ⟨block.parentRoot, parentPayloadStatus block parentBlock⟩) := by
    cases latest : store.latestMessages[v]? with
    | none => simp
    | some message =>
      cases supportedOk : store.getSupportedNode message <;>
        simp [supportedOk, Except.toOption]
  rw [supports]
  constructor
  · rintro ⟨⟨inside, ⟨validator, found, isActive⟩, voter⟩, unslashed, notKnown, supporting⟩
    exact ⟨inside, ⟨validator, found, by simpa [found] using unslashed, isActive, voter⟩,
      notKnown, supporting⟩
  · rintro ⟨inside, ⟨validator, found, unslashed, isActive, voter⟩, notKnown, supporting⟩
    exact ⟨⟨inside, ⟨validator, found, isActive⟩, voter⟩, by simp [found, unslashed], notKnown,
      supporting⟩

/-- The store's discount of a block is the stake of the voters for its parent, less an adversary. -/
theorem exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount {head root : Root}
    {balanceSource : BeaconState preset fork} {firstSlot : Slot}
    {block parentBlock : BeaconBlock preset fork} {discount : Gwei}
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- From PQ the voters of fork choice must read in the source; the empty range reads them.
    (voters : ∀ pq : .pq ≤ fork, ∃ indices,
      getForkChoiceIndices balanceSource pq = .ok indices)
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount) :
    -- With the two slots in any order, a last slot, committee members and an adversary exist.
    ∃ lastSlot participants adversary,
      -- The slot before the block is `lastSlot`, with no underflow.
      subChecked block.slot 1 = .ok lastSlot ∧
      -- The committee members of the slots between the blocks are `participants`, empty if none.
      store.getCommitteesBetweenSlots config head firstSlot lastSlot = .ok participants ∧
      -- The adversary is the store's adversarial weight of those slots.
      store.computeAdversarialWeight config head balanceSource firstSlot lastSlot =
        .ok adversary ∧
      -- The discount is the stake below less the adversary, or zero when the adversary is larger.
      discount.toNat =
        -- A validator weighs its effective balance in the source of balances.
        stake (fun v => balanceAt balanceSource v.toNat)
          -- The voters for the parent come from those members.
          (store.parentVotersOf balanceSource participants block parentBlock) -
            adversary.toNat ∧
      -- If the parent is earlier, both counted nodes are ancestors of the block's pending node.
      (parentBlock.slot < block.slot →
        ∀ node ∈ [{ root := block.parentRoot },
          { root := block.parentRoot, payloadStatus := parentPayloadStatus block parentBlock }],
          store.isAncestor { root } node = .ok true) := by
  have ancestry : parentBlock.slot < block.slot →
      ∀ node ∈ [⟨block.parentRoot, .pending⟩,
        ⟨block.parentRoot, parentPayloadStatus block parentBlock⟩],
        store.isAncestor ⟨root, .pending⟩ node = .ok true := by
    intro lower node member
    rcases List.mem_pair.mp member with rfl | rfl
    · exact isAncestor_pending_parent_of_slot_lt (block_ok_iff.mp blockOk)
        (block_ok_iff.mp parentOk) lower
    · exact isAncestor_of_getAncestor (getAncestor_parent_of_slot_lt
        (block_ok_iff.mp blockOk) (block_ok_iff.mp parentOk) lower)
  obtain ⟨same, zero⟩ | ⟨parentNodes, lastEmpty, parentSupport, adversary, gloasNodes,
    beforeNodes, lastEmptyOk, supportOk, adversaryOk, final⟩ :=
      computeEmptySlotSupportDiscount_steps blockOk parentOk firstOk discountOk
  · -- The block is at the slot after its parent: the range ends before it starts.
    subst zero
    rw [addChecked_ok_iff, UInt64.toNat_one] at firstOk
    have lastOk : subChecked block.slot 1 = .ok parentBlock.slot := by
      rw [subChecked_ok_iff, UInt64.toNat_one, ← same]
      omega
    have empty : parentBlock.slot < firstSlot := by
      rw [UInt64.lt_iff_toNat_lt]
      omega
    -- Committees without a member have no voter.
    have noVoter : store.parentVotersOf balanceSource ∅ block parentBlock = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v member =>
        absurd (mem_parentVotersOf.mp member).1 Std.TreeSet.not_mem_emptyc
    exact ⟨parentBlock.slot, ∅, 0, lastOk, getCommitteesBetweenSlots_of_gt empty,
      computeAdversarialWeight_of_gt empty voters, (by rw [noVoter, stake_empty]; rfl), ancestry⟩
  subst final
  -- The votes that the store counts are the stake of the voters for its list of nodes.
  obtain ⟨participants, voters, participantsOk, members, staked⟩ :=
    exists_stake_of_getNodeSupportBetweenSlots supportOk
  -- From PQ the support read the voters of fork choice, so each condition on them is one read.
  have voterRead : ∀ v, (∀ (pq : .pq ≤ fork) indices,
      getForkChoiceIndices balanceSource pq = .ok indices → v ∈ indices) ↔
      ∀ pq : .pq ≤ fork, ∃ indices,
        getForkChoiceIndices balanceSource pq = .ok indices ∧ v ∈ indices := by
    intro v
    constructor
    · intro voter pq
      simp only [getNodeSupportBetweenSlots, pq, ↓reduceDIte, bind_ok_iff] at supportOk
      obtain ⟨_, _, indices, indicesOk, _⟩ := supportOk
      exact ⟨indices, indicesOk, voter pq indices indicesOk⟩
    · intro voter pq indices indicesOk
      obtain ⟨indices', read, listed⟩ := voter pq
      rw [indicesOk, Except.ok.injEq] at read
      exact read ▸ listed
  refine ⟨lastEmpty, participants, adversary, lastEmptyOk, participantsOk, adversaryOk, ?_,
    ancestry⟩
  rw [toNat_saturatingSub, ← staked]
  congr 2
  ext v
  rw [members, mem_parentVotersOf]
  simp only [voterRead]
  refine and_congr_right fun inside => ?_
  -- A member shows that the parent is at an earlier slot than the block.
  have lower := lt_of_mem_getCommitteesBetweenSlots firstOk lastEmptyOk participantsOk inside
  -- The store's list holds the same nodes as the two nodes of the parent.
  by_cases gloas : .glamsterdam ≤ fork
  · obtain ⟨parentNode, walk, listed⟩ := gloasNodes gloas
    rw [getAncestor_parent_of_slot_lt (block_ok_iff.mp blockOk) (block_ok_iff.mp parentOk)
      lower, Except.ok.injEq] at walk
    subst walk listed
    simp only [List.mem_pair]
  · rw [beforeNodes gloas]
    simp only [List.mem_singleton,
      parentPayloadStatus_of_lt (block := block) (parent := parentBlock)
        (Nat.lt_of_not_le gloas), or_self]

/-- The store's discount of a block is at most the honest stake of the voters for its parent. -/
theorem le_honest_parentVotersOf_of_computeEmptySlotSupportDiscount {J : Set ValidatorIndex}
    [DecidablePred (· ∈ J)] {head root : Root} {balanceSource : BeaconState preset fork}
    {firstSlot lastSlot : Slot} {block parentBlock : BeaconBlock preset fork}
    {participants : Std.TreeSet ValidatorIndex} {discount : Gwei}
    -- The store holds `block` at `root`.
    (blockOk : store.block root = .ok block)
    -- The store holds `parentBlock` at the parent root of `block`.
    (parentOk : store.block block.parentRoot = .ok parentBlock)
    -- The slot after the parent is `firstSlot`, with no overflow.
    (firstOk : addChecked parentBlock.slot 1 = .ok firstSlot)
    -- The slot before the block is `lastSlot`, with no underflow.
    (lastOk : subChecked block.slot 1 = .ok lastSlot)
    -- The voters come from the committees of the slots between the parent and the block.
    (participantsOk :
      store.getCommitteesBetweenSlots config head firstSlot lastSlot = .ok participants)
    -- At PQ the current core covers the active members of these committees.
    (cover : Store.ForkChoiceVotersCover balanceSource
      (Store.activeMembers balanceSource participants))
    -- The store's discount of the block for the empty slots before it is `discount`.
    (discountOk :
      store.computeEmptySlotSupportDiscount config head balanceSource root = .ok discount)
    -- Each effective balance of the source must be a whole number of increments.
    (aligned : EffectiveBalancesAligned balanceSource)
    -- An increment must be a whole number of 100 Gwei, as 10^9 Gwei in the presets is.
    --
    -- The Phase 0 beacon chain specification sets the increment, §Presets, Gwei values.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- No known equivocator is honest.
    (dishonest : ∀ v ∈ store.equivocatingIndices, v ∉ J)
    -- The Byzantine validators, outside `J`, hold at most β of the stake of the active members.
    (byzantine :
      -- The adversary's own range may differ, and Lemmas 4 and 3 need this bound for it too.
      ByzantineStakeAtMost (fun v => balanceAt balanceSource v.toNat)
        -- Those are the active members of the committees above.
        (activeMembers balanceSource participants) J
        -- Here β is the threshold of the configuration, in percent.
        config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat 100) :
    -- The discount is at most the stake below, the honest bound of Definition 5 under Assumption 2.
    discount.toNat ≤
      -- A validator weighs its effective balance in the source of balances, and is active there.
      stake (fun v => balanceAt balanceSource v.toNat)
        -- These are the voters in `J` by the store's votes; an honest one may have voted later.
        {v ∈ store.parentVotersOf balanceSource participants block parentBlock | v ∈ J} := by
  -- At the slot after the parent the discount is zero; otherwise the support read the voters.
  obtain ⟨-, zero⟩ | ⟨_, _, _, _, _, _, _, supportOk, _, _⟩ :=
    computeEmptySlotSupportDiscount_steps blockOk parentOk firstOk discountOk
  · subst zero
    exact Nat.zero_le _
  have voters : ∀ pq : .pq ≤ fork, ∃ indices,
      getForkChoiceIndices balanceSource pq = .ok indices := fun pq => by
    simp only [getNodeSupportBetweenSlots, pq, ↓reduceDIte, bind_ok_iff] at supportOk
    obtain ⟨_, _, indices, indicesOk, _⟩ := supportOk
    exact ⟨indices, indicesOk⟩
  obtain ⟨last, found, adversary, lastFound, foundOk, adversaryOk, equation, -⟩ :=
    exists_stake_parentVotersOf_of_computeEmptySlotSupportDiscount blockOk parentOk firstOk
      voters discountOk
  rw [lastOk, Except.ok.injEq] at lastFound
  subst lastFound
  rw [participantsOk, Except.ok.injEq] at foundOk
  subst foundOk
  -- The store reads the weight and the known equivocators of the committees.
  obtain ⟨weight, equivocation, weightOk, equivocationOk⟩ :=
    computeAdversarialWeight_eq_ok adversaryOk
  obtain ⟨counted, countedOk, equivocators⟩ :=
    exists_stake_equivocatorsOf_of_getEquivocationScore equivocationOk
  rw [participantsOk, Except.ok.injEq] at countedOk
  subst countedOk
  -- The adversary and the equivocators cover the Byzantine share of the active members.
  have cover := threshold_mul_stake_le_of_computeAdversarialWeight weightOk equivocationOk
    adversaryOk
    (stake_le_computeCommitteeWeightBetweenSlots cover participantsOk weightOk
      fun v member => mem_activeMembers.mp member)
    fun v _ => balanceAt_mod_of_aligned aligned increment _
  rw [← equivocators] at cover
  -- No voter is a known equivocator, so the Byzantine voters fit under the adversary.
  rw [equation]
  exact sub_le_honest_support byzantine
    ((Finset.filter_subset _ _).trans (countedMembers_subset_activeMembers))
    (equivocatorsOf_subset_activeMembers)
    (Finset.disjoint_left.mpr fun v voter equivocator =>
      (mem_parentVotersOf.mp voter).2.2.1 (Finset.mem_filter.mp equivocator).2)
    (fun v member => dishonest v (Finset.mem_filter.mp member).2) cover

end Store

end EthLib.Consensus
