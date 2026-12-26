module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Indicators
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# The margin drift bound from a reserve over runs

A member's margin pays for the drift of the window weights from the source's balances.

The drift bound compares the source state with a near receiver's justified state.

A run joins the two states, at most four epochs apart, unless two honest stores collide.

So a reserve over every such run gives the drift bound.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Whether the validator at a position is in the attesting set of an epoch.

Before PQ it is active. From PQ the position must name an index, which attests. -/
def attestingAtPosition (state : BeaconState preset fork) (epoch : Epoch) (index : ℕ)
    (validator : Validator) : Bool :=
  if .pq ≤ fork then
    decide (index < 2 ^ 64) && isAttestingAtFork state index.toUInt64 validator epoch
  else isActiveValidator validator epoch

/-- The effective balance at a position, when it holds a validator of the attesting set.

That attesting set is the one of the state's epoch.

Before PQ that is an active validator. From PQ the position must also name an index. -/
def attestingBalanceAt (state : BeaconState preset fork) (index : ℕ) : ℕ :=
  if (state.validators.data[index]?).any
      (attestingAtPosition state (getCurrentEpoch state) index) then
    balanceAt state index
  else 0

/-- The active stake that a later state gains over an earlier one, position by position.

A position counts its rise only: a fall elsewhere does not offset it. -/
def activeRise (before after : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range after.validators.data.size,
    (attestingBalanceAt after i - attestingBalanceAt before i)

set_option linter.unusedVariables false in
/-- The balance that the margin weighs at a validator in a store:

its effective balance when the store reads it as a voter of fork choice in the state.

It is zero otherwise or when the read fails.

Before PQ the voters are the unslashed active validators. -/
def voterBalanceAt {config : Config} (_store : Store preset fork) (state : BeaconState preset fork)
    (v : ValidatorIndex) : ℕ :=
  if v ∈ (((Store.forkChoiceBalances state).toOption.getD []).map (·.1)).toFinset then
    balanceAt state v.toNat
  else 0

/-- A stake read at the positions of some indices is the sum over their distinct positions. -/
private theorem stake_toNat_eq_sum (g : ℕ → ℕ) (indices : List ValidatorIndex) :
    stake (fun v => g v.toNat) indices.toFinset = ∑ i ∈ indices.toFinset.image (·.toNat), g i := by
  rw [Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same]
  rfl

/-- At the position of an index, the attesting test reads the index. -/
private theorem attestingAtPosition_index (state : BeaconState preset fork) (epoch : Epoch)
    (v : ValidatorIndex) (validator : Validator) :
    attestingAtPosition state epoch v.toNat validator =
      isAttestingAtFork state v validator epoch := by
  unfold attestingAtPosition
  by_cases pq : Fork.pq ≤ fork
  · simp [pq, v.toNat_lt]
  · simp [pq, isAttestingAtFork_of_lt (Nat.lt_of_not_le pq)]

/-- At the position of an index, the attesting balance reads the index. -/
private theorem attestingBalanceAt_index (state : BeaconState preset fork) (v : ValidatorIndex) :
    attestingBalanceAt state v.toNat =
      if (state.validators.data[v.toNat]?).any
          (isAttestingAtFork state v · (getCurrentEpoch state)) then
        balanceAt state v.toNat
      else 0 := by
  unfold attestingBalanceAt
  rw [show attestingAtPosition state (getCurrentEpoch state) v.toNat =
      (isAttestingAtFork state v · (getCurrentEpoch state)) from
    funext (attestingAtPosition_index state _ v)]

/-- The active balance is zero at a position outside the registry. -/
private theorem attestingBalanceAt_of_le (state : BeaconState preset fork) {i : ℕ}
    (out : state.validators.data.size ≤ i) : attestingBalanceAt state i = 0 := by
  have : state.validators.data[i]? = none := Array.getElem?_eq_none out
  simp [attestingBalanceAt, this]

/-- A rise outside the registry of the later state is zero. -/
private theorem sub_attestingBalanceAt_of_le (before after : BeaconState preset fork) {i : ℕ}
    (out : after.validators.data.size ≤ i) :
    attestingBalanceAt after i - attestingBalanceAt before i = 0 := by
  rw [attestingBalanceAt_of_le after out, Nat.zero_sub]

/-- The active stake over a set of positions is at most the earlier one plus the rise. -/
private theorem sum_attestingBalanceAt_le (before after : BeaconState preset fork) (S : Finset ℕ) :
    ∑ i ∈ S, attestingBalanceAt after i ≤
      ∑ i ∈ S, attestingBalanceAt before i + activeRise before after := by
  have step : ∑ i ∈ S, attestingBalanceAt after i ≤
      ∑ i ∈ S, attestingBalanceAt before i +
        ∑ i ∈ S, (attestingBalanceAt after i - attestingBalanceAt before i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  refine step.trans (Nat.add_le_add_left ?_ _)
  exact Finset.sum_le_sum_of_ne_zero fun i _ ne => by
    simp only [Finset.mem_range]
    by_contra out
    exact ne (sub_attestingBalanceAt_of_le before after (by omega))

set_option linter.unusedVariables false in
/-- The balance that a store's window weight counts at a position of a state.

Before PQ it is the balance of a validator active in the state's epoch.

From PQ it is the balance of a voter of fork choice that the store reads in the state.

From PQ it is zero when that read fails. -/
def windowBalanceAt {config : Config} (_store : Store preset fork)
    (state : BeaconState preset fork) (i : ℕ) : ℕ :=
  if pq : .pq ≤ fork then
    if ((getForkChoiceIndices state pq).toOption.getD []).any (·.toNat == i) then
      balanceAt state i
    else 0
  else attestingBalanceAt state i

/-- The window stake that a later state gains over an earlier one in a store, position by position.

A position counts its rise only: a fall elsewhere does not offset it. -/
def windowRise (store : Store preset fork) (before after : BeaconState preset fork) : ℕ :=
  ∑ i ∈ Finset.range after.validators.data.size,
    (windowBalanceAt (config := config) store after i -
      windowBalanceAt (config := config) store before i)

/-- Before PQ the window rise is the active rise. -/
theorem windowRise_of_lt (before : fork < .pq) (store : Store preset fork)
    (s t : BeaconState preset fork) :
    windowRise (config := config) store s t = activeRise s t := by
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [windowRise, activeRise, windowBalanceAt, notPq, ↓reduceDIte]

/-- The window stake that a later state gains over an earlier one in a store, at some positions.

A window weight sums over its members' positions only. -/
def windowRiseOn (store : Store preset fork) (before after : BeaconState preset fork)
    (W : Finset ℕ) : ℕ :=
  ∑ i ∈ W, (windowBalanceAt (config := config) store after i -
    windowBalanceAt (config := config) store before i)

/-- The positions a store's window weight sums over:

from PQ, those of the members of some window's committees, deduplicated.

Before PQ any set. -/
def WindowSet (store : Store preset fork) (W : Finset ℕ) : Prop :=
  ∀ _ : .pq ≤ fork, ∃ (head : Root) (first finish : Slot) (participants : _),
    store.getCommitteesBetweenSlots config head first finish = .ok participants ∧
      W = participants.toList.toFinset.image (·.toNat)

/-- The window balance is zero at a position outside the registry. -/
private theorem windowBalanceAt_of_le (store : Store preset fork) (state : BeaconState preset fork)
    {i : ℕ} (out : state.validators.data.size ≤ i) :
    windowBalanceAt (config := config) store state i = 0 := by
  unfold windowBalanceAt
  split
  · have none : state.validators.data[i]? = none := Array.getElem?_eq_none out
    split <;> simp [balanceAt, none]
  · exact attestingBalanceAt_of_le state out

/-- The window stake over a set of positions is at most the earlier one plus the rise. -/
private theorem sum_windowBalanceAt_le (store : Store preset fork)
    (before after : BeaconState preset fork) (S : Finset ℕ) :
    ∑ i ∈ S, windowBalanceAt (config := config) store after i ≤
      ∑ i ∈ S, windowBalanceAt (config := config) store before i +
        windowRise (config := config) store before after := by
  have step : ∑ i ∈ S, windowBalanceAt (config := config) store after i ≤
      ∑ i ∈ S, windowBalanceAt (config := config) store before i +
        ∑ i ∈ S, (windowBalanceAt (config := config) store after i -
          windowBalanceAt (config := config) store before i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  refine step.trans (Nat.add_le_add_left ?_ _)
  exact Finset.sum_le_sum_of_ne_zero fun i _ ne => by
    simp only [Finset.mem_range]
    by_contra out
    exact ne (by rw [windowBalanceAt_of_le store after (by omega), Nat.zero_sub])

/-- The rise at some positions is at most the rise over the registry. -/
theorem windowRiseOn_le_windowRise (store : Store preset fork)
    (before after : BeaconState preset fork) (W : Finset ℕ) :
    windowRiseOn (config := config) store before after W ≤
      windowRise (config := config) store before after :=
  Finset.sum_le_sum_of_ne_zero fun i _ ne => by
    simp only [Finset.mem_range]
    by_contra out
    exact ne (by rw [windowBalanceAt_of_le store after (by omega), Nat.zero_sub])

namespace Store

variable {store : Store preset fork}

/-- Before PQ a range with a whole epoch weighs the active stake over the registry.

The weight is that stake, but at least one increment. -/
private theorem weight_of_covered (before : fork < .pq) {head : Root}
    {state : BeaconState preset fork} {first finish : Slot} {weight : Gwei}
    (covered : isFullValidatorSetCovered preset first finish = .ok true)
    (weightOk : store.computeCommitteeWeightBetweenSlots config head state first finish =
      .ok weight) :
    weight.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (∑ i ∈ Finset.range state.validators.data.size, attestingBalanceAt state i) := by
  rw [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots_of_covered before covered,
    mapError_ok_iff] at weightOk
  unfold getTotalActiveBalance at weightOk
  obtain ⟨indices, checked, totalOk⟩ := bind_ok_iff.mp weightOk
  obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  rw [value, stake_toNat_eq_sum]
  congr 1
  have inRange := AttestingSetsInRange.of_lt before state
  have same : (Finset.range state.validators.data.size).filter
      (fun i => (state.validators.data[i]?).any
        (attestingAtPosition state (getCurrentEpoch state) i) = true) =
        indices.toFinset.image (·.toNat) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨-, attesting⟩
      cases found : state.validators.data[i]? with
      | none => simp [found] at attesting
      | some validator =>
        simp only [found, Option.any_some] at attesting
        have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
        have fits : i < 2 ^ 64 := lt_of_getActiveValidatorIndicesChecked_ok before checked found
          (by simpa [attestingAtPosition, notPq, isActiveValidatorAtFork] using attesting)
        have fits' : i.toUInt64.toNat = i := by
          rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
        refine ⟨i.toUInt64, (mem_iff_of_getActiveValidatorIndicesChecked_ok inRange checked).mpr
          ⟨validator, by rw [fits']; exact found, ?_⟩, fits'⟩
        rw [← attestingAtPosition_index, fits']
        exact attesting
    · rintro ⟨v, member, rfl⟩
      obtain ⟨validator, found, attesting⟩ :=
        (mem_iff_of_getActiveValidatorIndicesChecked_ok inRange checked).mp member
      exact ⟨(Array.getElem?_eq_some_iff.mp found).1,
        by simp [found, attestingAtPosition_index, attesting]⟩
  rw [← same, Finset.sum_filter]
  rfl

/-- Before PQ a range with committees weighs the active stake over their positions. -/
private theorem weight_of_partial (before : fork < .pq) {head : Root}
    {state : BeaconState preset fork} {first finish : Slot} {weight : Gwei}
    (empty : ¬ finish < first) (whole : ¬ isFullValidatorSetCovered preset first finish = .ok true)
    (weightOk : store.computeCommitteeWeightBetweenSlots config head state first finish =
      .ok weight) :
    ∃ participants, store.getCommitteesBetweenSlots config head first finish = .ok participants ∧
      weight.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (∑ i ∈ participants.toList.toFinset.image (·.toNat), attestingBalanceAt state i) := by
  have notGt : ¬first > finish := empty
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots, bind_ok_iff, pure,
    Except.pure, Except.ok.injEq] at weightOk
  obtain ⟨⟨_, members⟩, weightOk, rfl⟩ := weightOk
  simp only [EthLib.Consensus.Store.computeCommitteeWeightAndMembers, notGt, ↓reduceIte, notPq,
    ↓reduceDIte, bind_ok_iff] at weightOk
  obtain ⟨covered, coveredOk, weightOk⟩ := weightOk
  cases covered
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, mapError_ok_iff,
      EthLib.Consensus.committeeWeightOf] at weightOk
    obtain ⟨found, foundOk, total, ⟨active, activeOk, totalOk⟩, final⟩ := weightOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at final
    obtain ⟨rfl, -⟩ := final
    refine ⟨found, foundOk, ?_⟩
    obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp totalOk
    rw [value, stake_toNat_eq_sum]
    congr 1
    -- The store's filter keeps the members in the attesting set of the source's epoch.
    have same : found.toList.toFinset.filter
        (fun v => (state.validators.data[v.toNat]?).any
          (isAttestingAtFork state v · (getCurrentEpoch state)) = true) =
          active.toFinset := by
      ext v
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨member, attesting⟩
        cases found' : state.validators.data[v.toNat]? with
        | none => simp [found'] at attesting
        | some validator =>
          simp only [found', Option.any_some] at attesting
          exact mem_filterM_ok_of_test activeOk member
            (EthLib.Consensus.Store.attestsIn_of_attesting found' attesting)
      · intro member
        refine ⟨mem_of_filterM_ok activeOk member, ?_⟩
        obtain ⟨validator, found', attesting⟩ :=
          EthLib.Consensus.Store.exists_attesting_of_attestsIn before
            (passes_of_mem_filterM_ok activeOk member)
        simp [found', attesting]
    have inj : ∀ a b : ValidatorIndex, a.toNat = b.toNat → a = b := fun a b same =>
      UInt64.toNat_inj.mp same
    rw [Finset.sum_image fun a _ b _ => inj a b, Finset.sum_image fun a _ b _ => inj a b,
      ← same, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => (attestingBalanceAt_index state v).symm
  · exact absurd coveredOk whole

/-- From PQ a range weighs the store's voters among its committees' members, at least one increment.

The sum runs over the positions that the members name. -/
private theorem weight_of_pq (pq : .pq ≤ fork) {head : Root} {state : BeaconState preset fork}
    {first finish : Slot} {weight : Gwei} (empty : ¬ finish < first)
    (weightOk : store.computeCommitteeWeightBetweenSlots config head state first finish =
      .ok weight) :
    ∃ participants, store.getCommitteesBetweenSlots config head first finish = .ok participants ∧
      weight.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (∑ i ∈ participants.toList.toFinset.image (·.toNat),
          windowBalanceAt (config := config) store state i) := by
  have notGt : ¬first > finish := empty
  simp only [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots,
    EthLib.Consensus.Store.computeCommitteeWeightAndMembers, notGt, ↓reduceIte, pq,
    ↓reduceDIte, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at weightOk
  obtain ⟨_, ⟨found, foundOk, indices, indicesOk, total, totalOk, rfl⟩, rfl⟩ := weightOk
  refine ⟨found, foundOk, ?_⟩
  obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  rw [value]
  congr 1
  have inj : ∀ a b : ValidatorIndex, a.toNat = b.toNat → a = b := fun a b same =>
    UInt64.toNat_inj.mp same
  rw [Finset.sum_image fun a _ b _ => inj a b]
  unfold stake
  rw [List.toFinset_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  -- A member weighs when the store counts it as a voter.
  have voter : indices.any (·.toNat == v.toNat) = indices.contains v := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨x, member, same⟩
      rw [beq_iff_eq] at same
      rwa [← inj x v same]
    · exact fun member => ⟨v, member, beq_self_eq_true _⟩
  simp only [windowBalanceAt, pq, ↓reduceDIte, indicesOk, Except.toOption, Option.getD_some,
    voter]

/-- From PQ, a nonempty window that weighs reads the store's voters of fork choice in its state. -/
theorem getForkChoiceIndices_ok_of_weight (pq : .pq ≤ fork) {head : Root}
    {state : BeaconState preset fork} {first finish : Slot} {weight : Gwei}
    (empty : ¬ finish < first)
    (weightOk : store.computeCommitteeWeightBetweenSlots config head state first finish =
      .ok weight) :
    ∃ indices, getForkChoiceIndices state pq = .ok indices := by
  have notGt : ¬first > finish := empty
  simp only [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots,
    EthLib.Consensus.Store.computeCommitteeWeightAndMembers, notGt, ↓reduceIte, pq,
    ↓reduceDIte, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at weightOk
  obtain ⟨_, ⟨_, _, indices, indicesOk, -⟩, -⟩ := weightOk
  exact ⟨indices, indicesOk⟩

/-- A window weighs at most its weight from another source of balances plus the window rise.

Both weights read the same committees, from the head's chain.

They read the store's voters of fork choice in each state. -/
theorem computeCommitteeWeightBetweenSlots_le_add_windowRise {head : Root}
    {before after : BeaconState preset fork} {first finish : Slot} {weight beforeWeight : Gwei}
    (afterOk : store.computeCommitteeWeightBetweenSlots config head after first finish =
      .ok weight)
    (beforeOk : store.computeCommitteeWeightBetweenSlots config head before first finish =
      .ok beforeWeight) :
    weight.toNat ≤ beforeWeight.toNat + windowRise (config := config) store before after := by
  by_cases empty : finish < first
  · rw [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots_of_gt empty,
      Except.ok.injEq] at afterOk
    subst afterOk
    simp
  by_cases pq : Fork.pq ≤ fork
  · obtain ⟨participants, found, afterEq⟩ := weight_of_pq pq empty afterOk
    obtain ⟨participants', found', beforeEq⟩ := weight_of_pq pq empty beforeOk
    obtain rfl : participants' = participants := Except.ok.inj (found'.symm.trans found)
    rw [afterEq, beforeEq]
    have rise := sum_windowBalanceAt_le (config := config) store before after
      (Finset.image (·.toNat) participants'.toList.toFinset)
    omega
  have early : fork < .pq := Nat.lt_of_not_le pq
  rw [windowRise_of_lt early]
  by_cases whole : isFullValidatorSetCovered preset first finish = .ok true
  · rw [weight_of_covered early whole afterOk, weight_of_covered early whole beforeOk]
    have rise := sum_attestingBalanceAt_le before after (Finset.range after.validators.data.size)
    have shrink : ∑ i ∈ Finset.range after.validators.data.size, attestingBalanceAt before i ≤
        ∑ i ∈ Finset.range before.validators.data.size, attestingBalanceAt before i :=
      Finset.sum_le_sum_of_ne_zero fun i _ ne => by
        simp only [Finset.mem_range]
        by_contra out
        exact ne (attestingBalanceAt_of_le before (by omega))
    omega
  obtain ⟨participants, found, afterEq⟩ := weight_of_partial early empty whole afterOk
  obtain ⟨participants', found', beforeEq⟩ := weight_of_partial early empty whole beforeOk
  obtain rfl : participants' = participants := Except.ok.inj (found'.symm.trans found)
  rw [afterEq, beforeEq]
  have rise := sum_attestingBalanceAt_le before after
    (Finset.image (·.toNat) participants'.toList.toFinset)
  omega

/-- A nonempty window weighs at most its weight from another balance source plus the window rise.

That rise is at the positions the window sums:

from PQ its members'. -/
theorem computeCommitteeWeightBetweenSlots_le_add_windowRiseOn {head : Root}
    {before after : BeaconState preset fork} {first finish : Slot} {weight beforeWeight : Gwei}
    (empty : ¬ finish < first)
    (afterOk : store.computeCommitteeWeightBetweenSlots config head after first finish =
      .ok weight)
    (beforeOk : store.computeCommitteeWeightBetweenSlots config head before first finish =
      .ok beforeWeight) :
    ∃ W, WindowSet (config := config) store W ∧
      weight.toNat ≤ beforeWeight.toNat + windowRiseOn (config := config) store before after W := by
  by_cases pq : Fork.pq ≤ fork
  · obtain ⟨participants, found, afterEq⟩ := weight_of_pq pq empty afterOk
    obtain ⟨participants', found', beforeEq⟩ := weight_of_pq pq empty beforeOk
    obtain rfl : participants' = participants := Except.ok.inj (found'.symm.trans found)
    refine ⟨_, fun _ => ⟨head, first, finish, participants', found', rfl⟩, ?_⟩
    rw [afterEq, beforeEq]
    have rise : ∑ i ∈ Finset.image (·.toNat) participants'.toList.toFinset,
        windowBalanceAt (config := config) store after i ≤
        ∑ i ∈ Finset.image (·.toNat) participants'.toList.toFinset,
          windowBalanceAt (config := config) store before i +
          windowRiseOn (config := config) store before after
            (Finset.image (·.toNat) participants'.toList.toFinset) := by
      unfold windowRiseOn
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by omega
    omega
  have early : fork < .pq := Nat.lt_of_not_le pq
  refine ⟨Finset.range after.validators.data.size, fun late => absurd late pq, ?_⟩
  exact computeCommitteeWeightBetweenSlots_le_add_windowRise afterOk beforeOk

end Store

/-- An assumption on the runs from a source: a reserve covers their drift over four epochs.

It asks of every state that a run reaches from the source, with an epoch at most four later.

It also asks of every store that reads the voters of fork choice in that state.

It asks only of a state where no honest validator is slashed.

A run alone could slash them: it can carry any block that the honest keys could sign.

Three times the fall of any honest validators' voter stake counts.

So does the rise of the proposer score, and their sum is at most the reserve.

Take a store that also reads the source's voters from PQ.

In it, the sum with the rise of the window stake at each position is at most the reserve too.

An empty window reads no voters and weighs nothing, so it needs only the first sum. -/
def RunDriftReserve (source : BeaconState preset fork) (shift : ℕ) : Prop :=
  ∀ (store : Store preset fork) (state : BeaconState preset fork) (score sourceScore : Gwei),
    (∃ balances, Store.forkChoiceBalances state = .ok balances) →
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    computeProposerScore config state = .ok score →
    computeProposerScore config source = .ok sourceScore →
    ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
    3 * stake (fun v => voterBalanceAt (config := config) store source v -
        voterBalanceAt (config := config) store state v) p +
      (score.toNat - sourceScore.toNat) ≤ shift ∧
    ∀ W, WindowSet (config := config) store W →
    ((∀ pq : .pq ≤ fork, ∃ indices, getForkChoiceIndices source pq = .ok indices) →
      3 * stake (fun v => voterBalanceAt (config := config) store source v -
          voterBalanceAt (config := config) store state v) p +
        windowRiseOn (config := config) store source state W +
          (score.toNat - sourceScore.toNat) ≤ shift)

/-- A set's stake falls by at most the fall over any larger set. -/
private theorem stake_le_add_fall (before after : ValidatorIndex → ℕ)
    {s t : Finset ValidatorIndex} (sub : s ⊆ t) :
    stake before s ≤ stake after s + stake (fun v => before v - after v) t :=
  calc stake before s ≤ stake after s + stake (fun v => before v - after v) s := by
        unfold stake
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun v _ => by omega
    _ ≤ _ := Nat.add_le_add_left (stake_mono sub) _

/-- A computed proposer score reads the voters of fork choice.

Before PQ that read always succeeds.

From PQ the score binds `getForkChoiceIndices`, the read that `forkChoiceBalances` binds. -/
private theorem forkChoiceBalances_exists_of_computeProposerScore
    {state : BeaconState preset fork} {score : Gwei}
    (scoreOk : computeProposerScore config state = .ok score) :
    ∃ balances, Store.forkChoiceBalances state = .ok balances := by
  by_cases pq : Fork.pq ≤ fork
  · unfold computeProposerScore calculateCommitteeFraction at scoreOk
    rw [dite_eq_left pq] at scoreOk
    -- The first successful bind of the score reads the indices that the voters' read binds.
    obtain ⟨indices, indicesOk, -⟩ := bind_ok_iff.mp scoreOk
    refine ⟨unslashedBalancesOf state (some indices), ?_⟩
    simp only [Store.forkChoiceBalances, pq, ↓reduceDIte, indicesOk, bind, Except.bind, pure,
      Except.pure]
  · exact Store.forkChoiceBalances_exists_of_lt (Nat.lt_of_not_le pq) state

/-- A reserve over the runs from a call's source gives the drift bound, or two stores collide. -/
theorem Execution.windowMarginDriftNear_of_runDriftReserve {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts as the same store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state has the properties that each valid block keeps.
    (sound : Invariant anchorState)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of historical roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {last : ℕ}
    -- Up to `last`, honest stores hold only blocks with nonzero state roots.
    (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- Up to `last`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) last) {horizon : Epoch}
    -- Up to `last`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {n : ℕ}
    -- The call happens after `n` events, by the time `last`.
    (callTime : (e.world n).time ≤ last)
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    -- The caller's store holds `source` as the state of the checkpoint.
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    -- The call's source is a checkpoint on the parent's chain, recent for the parent.
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    {shift : ℕ}
    -- A reserve, with the shift `shift`, covers the drift of the runs from the source.
    (reserve : RunDriftReserve (config := config) (checks := checks) (J := J) source shift) :
    -- The drift bound holds for the windows after the parent, up to `last`.
    WindowMarginDriftNear (e := e) parentRoot parent n last checkpoint source shift ∨
      -- Or two honest stores collide on a root by `last`.
      HonestCollision (e := e) last := by
  by_cases collision : HonestCollision (e := e) last
  · exact .inr collision
  left
  intro w hw k head state score sourceScore current epoch first finish maximum sourceMaximum
    low high upToDate headOk parentHeld descends currentOk epochOk near ordered read firstOk
    finishOk stateOk scoreOk sourceScoreOk maximumOk sourceMaximumOk p q inP inQ
  -- The justified epoch is within the horizon, so before the next fork.
  have justifiedLe := (e.justified_epoch_le_horizon anchored start sound anchorSlot slots bounded
    w hw k high).1
  -- A run joins the source to the receiver's justified state, at most four epochs later.
  obtain ⟨-, -, gap, run⟩ := (e.justifiedRun_of_sourceOnParentChain anchored start anchorSlot
    sound slots positive window nonzero caller hw callTime high sourceOk onChain stateOk read
    ordered epochOk near fun next mem =>
      Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp justifiedLe)
        (forkWindow next mem)).resolve_right collision
  have honest : ∀ v ∈ p ∪ q, v ∈ J := fun v mem =>
    (Finset.mem_union.mp mem).elim (inP v) (inQ v)
  -- No honest validator is slashed there: the justified block's state is counted.
  have clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false := by
    intro v hv
    obtain ⟨base, _, baseHeld, _, kept⟩ :=
      (e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) k w
        hw).checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp stateOk)
    have baseClean := unslashed w hw k base high ⟨_, base, baseHeld, .inl rfl⟩ v hv
    rcases kept with ⟨-, rfl⟩ | ⟨-, _, -, processed⟩
    · exact baseClean
    · exact (slashedFlagAt_processSlots processed v.toNat).trans baseClean
  -- The receiver's proposer score in its justified state reads that state's voters.
  have read := forkChoiceBalances_exists_of_computeProposerScore scoreOk
  have reserved := reserve ((e.world k).state w) state score sourceScore read run gap clean scoreOk
    sourceScoreOk (p ∪ q) honest
  -- The window weighs at most its source weight plus the window rise, and an empty one nothing.
  have windowLe : maximum.toNat + 3 * stake (fun v =>
        voterBalanceAt (config := config) ((e.world k).state w) source v -
          voterBalanceAt (config := config) ((e.world k).state w) state v) (p ∪ q) +
        (score.toNat - sourceScore.toNat) ≤ sourceMaximum.toNat + shift := by
    by_cases empty : finish < first
    · rw [EthLib.Consensus.Store.computeCommitteeWeightBetweenSlots_of_gt empty,
        Except.ok.injEq] at maximumOk
      subst maximumOk
      have := reserved.1
      simp only [UInt64.toNat_zero]
      omega
    -- A nonempty window reads the source's voters through its source weight.
    have sourceRead : ∀ pq : .pq ≤ fork, ∃ indices,
        getForkChoiceIndices source pq = .ok indices :=
      fun pq => Store.getForkChoiceIndices_ok_of_weight pq empty sourceMaximumOk
    obtain ⟨W, windowSet, rise⟩ :=
      Store.computeCommitteeWeightBetweenSlots_le_add_windowRiseOn empty maximumOk sourceMaximumOk
    have := reserved.2 W windowSet sourceRead
    omega
  -- Each honest set's voter stake falls by at most the fall of the two sets together.
  have fallP := stake_le_add_fall (voterBalanceAt (config := config) ((e.world k).state w) source)
    (voterBalanceAt (config := config) ((e.world k).state w) state) (s := p) (t := p ∪ q)
    Finset.subset_union_left
  have fallQ := stake_le_add_fall (voterBalanceAt (config := config) ((e.world k).state w) source)
    (voterBalanceAt (config := config) ((e.world k).state w) state) (s := q) (t := p ∪ q)
    Finset.subset_union_right
  show 2 * stake (voterBalanceAt (config := config) ((e.world k).state w) source) p +
      stake (voterBalanceAt (config := config) ((e.world k).state w) source) q +
      maximum.toNat + score.toNat ≤
    2 * stake (voterBalanceAt (config := config) ((e.world k).state w) state) p +
      stake (voterBalanceAt (config := config) ((e.world k).state w) state) q +
      sourceMaximum.toNat + sourceScore.toNat + shift
  omega

/-- An assumption on the runs from a source: honest validators lose at most `fall` of stake.

It asks of the same states and stores as the drift reserve, for any set of honest validators.

Each validator's fall of its voter balance counts alone.

A rise elsewhere does not offset it. -/
def RunFallWithin (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ (store : Store preset fork) (state : BeaconState preset fork),
    (∃ balances, Store.forkChoiceBalances state = .ok balances) →
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
    stake (fun v => voterBalanceAt (config := config) store source v -
      voterBalanceAt (config := config) store state v) p ≤ fall

/-- An assumption on the runs from a source: the window stake rises by at most `rise`.

It asks of the same states as the drift reserve, position by position.

The positions are those of a window's members.

It asks in every store that reads the source's voters of fork choice from PQ.

A nonempty window gives that read, and its members. -/
def RunRiseWithin (source : BeaconState preset fork) (rise : ℕ) : Prop :=
  ∀ (store : Store preset fork) (state : BeaconState preset fork),
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∀ W, WindowSet (config := config) store W →
    (∀ pq : .pq ≤ fork, ∃ indices, getForkChoiceIndices source pq = .ok indices) →
    windowRiseOn (config := config) store source state W ≤ rise

/-- The rise of the proposer score that a rise of its stake allows.

The score is a percent of its stake over the slots of an epoch, rounded down twice.

That stake counts at least one increment.

So each rounding adds at most one. -/
def scoreRiseBound (preset : Preset) (config : Config) (rise : ℕ) : ℕ :=
  (rise / preset.SLOTS_PER_EPOCH.toNat + 1) * config.PROPOSER_SCORE_BOOST.toNat / 100 + 1

/-- The balances that the proposer score totals, and none when a read fails.

Before PQ the score counts unslashed active validators.
From PQ `calculate_committee_fraction` counts the unslashed current core. -/
def scoreBalances (state : BeaconState preset fork) : List (ValidatorIndex × Gwei) :=
  if pq : .pq ≤ fork then
    match getForkChoiceIndices state pq with
    | .ok members => unslashedBalancesOf state (some members)
    | .error _ => []
  else unslashedActiveList state

/-- The stake that the proposer score totals. -/
def scoreStake (state : BeaconState preset fork) : ℕ :=
  stake (fun v => balanceAt state v.toNat) ((scoreBalances state).map (·.1)).toFinset

/-- An assumption on the runs from a source: the proposer score's stake rises by at most `rise`.

It asks of the same states as the drift reserve. -/
def RunScoreRiseWithin (source : BeaconState preset fork) (rise : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    scoreStake state ≤ scoreStake source + rise

/-- Before PQ the score's stake is the unslashed active stake.

Before PQ it rises by at most the active rise.

A validator unslashed in the later state was unslashed in the earlier one, if it was active. -/
private theorem scoreStake_le_add_activeRise (before : fork < .pq)
    {earlier later : BeaconState preset fork}
    (indexableBefore : earlier.RegistryIndexable) (indexableAfter : later.RegistryIndexable)
    (kept : SlashedPersistence earlier later) :
    scoreStake later ≤ scoreStake earlier + activeRise earlier later := by
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [scoreStake, scoreBalances, notPq, ↓reduceDIte]
  set U := ((unslashedActiveList later).map (·.1)).toFinset
  let old := fun v : ValidatorIndex =>
    if v ∈ ((unslashedActiveList earlier).map (·.1)).toFinset then balanceAt earlier v.toNat
    else 0
  -- Each validator of the later set weighs its earlier unslashed balance plus its rise.
  have pointwise : ∀ v ∈ U, balanceAt later v.toNat ≤ old v +
      (attestingBalanceAt later v.toNat - attestingBalanceAt earlier v.toNat) := by
    intro v member
    obtain ⟨w, found, active, clean⟩ :=
      (mem_unslashedActiveBalances_iff indexableAfter).mp (List.mem_toFinset.mp member)
    have now : attestingBalanceAt later v.toNat = balanceAt later v.toNat := by
      simp [attestingBalanceAt_index, found, active]
    by_cases was : v ∈ ((unslashedActiveList earlier).map (·.1)).toFinset
    · obtain ⟨a, foundA, activeA, -⟩ :=
        (mem_unslashedActiveBalances_iff indexableBefore).mp (List.mem_toFinset.mp was)
      have then' : attestingBalanceAt earlier v.toNat = balanceAt earlier v.toNat := by
        simp [attestingBalanceAt_index, foundA, activeA]
      simp only [old, was, ↓reduceIte]
      omega
    · -- A validator active before was slashed there, so it is slashed after: it is not here.
      have none : attestingBalanceAt earlier v.toNat = 0 := by
        cases foundA : earlier.validators.data[v.toNat]? with
        | none => simp [attestingBalanceAt_index, foundA]
        | some a =>
          cases activeA : isAttestingAtFork earlier v a (getCurrentEpoch earlier)
          · simp [attestingBalanceAt_index, foundA, activeA]
          · cases slashedA : a.slashed
            · exact absurd (List.mem_toFinset.mpr
                (mem_unslashedActiveBalances_of_found foundA activeA slashedA)) was
            · obtain ⟨w', found', marked⟩ := kept _ a foundA slashedA
              rw [found] at found'
              cases found'
              simp [clean] at marked
      simp only [old, was, ↓reduceIte]
      omega
  have split : stake (fun v => balanceAt later v.toNat) U ≤ stake old U +
      stake (fun v => attestingBalanceAt later v.toNat - attestingBalanceAt earlier v.toNat) U := by
    unfold stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum pointwise
  -- The earlier balances count only validators of the earlier set.
  have kept' : stake old U ≤ stake (fun v => balanceAt earlier v.toNat)
      ((unslashedActiveList earlier).map (·.1)).toFinset := by
    refine le_of_le_of_eq (Finset.sum_le_sum_of_ne_zero fun v _ ne => ?_)
      (Finset.sum_congr rfl fun v member => ?_)
    · by_contra out
      exact ne (by simp only [old, out, ↓reduceIte])
    · simp only [old, member, ↓reduceIte]
  -- The rises sit at distinct positions of the later registry.
  have rises :
      stake (fun v => attestingBalanceAt later v.toNat - attestingBalanceAt earlier v.toNat) U ≤
      activeRise earlier later := by
    rw [stake_toNat_eq_sum (fun i => attestingBalanceAt later i - attestingBalanceAt earlier i)]
    refine Finset.sum_le_sum_of_subset fun i member => ?_
    obtain ⟨v, inU, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨w, found, -, -⟩ :=
      (mem_unslashedActiveBalances_iff indexableAfter).mp (List.mem_toFinset.mp inU)
    exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1
  omega

/-- A computed proposer score totals the score's stake. -/
private theorem score_total {state : BeaconState preset fork} {score : Gwei}
    (scoreOk : computeProposerScore config state = .ok score) :
    ∃ total weight product : Gwei,
      total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (scoreStake state) ∧
      divChecked total preset.SLOTS_PER_EPOCH = .ok weight ∧
      mulChecked weight config.PROPOSER_SCORE_BOOST = .ok product ∧ score = product / 100 := by
  unfold computeProposerScore calculateCommitteeFraction at scoreOk
  -- Both readers feed the same total, division and checked product.
  have tail : ∀ {balances : List (ValidatorIndex × Gwei)}, balances = scoreBalances state →
      (do
        let total ← (getTotalBalance state (balances.map (·.1))).mapError .accessor
        let weight ← (divChecked total preset.SLOTS_PER_EPOCH).mapError .arith
        return (← (mulChecked weight config.PROPOSER_SCORE_BOOST).mapError .arith) / 100 :
        Except ForkChoiceError Gwei) = .ok score →
      ∃ total weight product : Gwei,
        total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (scoreStake state) ∧
        divChecked total preset.SLOTS_PER_EPOCH = .ok weight ∧
        mulChecked weight config.PROPOSER_SCORE_BOOST = .ok product ∧ score = product / 100 := by
    intro balances same ok
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨total, totalOk, weight, weightOk, product, productOk, rfl⟩ := ok
    obtain ⟨-, -, eq⟩ := getTotalBalance_ok_iff_stake.mp totalOk
    exact ⟨total, weight, product, by simpa only [same, scoreStake] using eq, weightOk,
      productOk, rfl⟩
  dsimp only at scoreOk
  split at scoreOk
  · rename_i pq
    obtain ⟨members, read, rest⟩ := bind_ok_iff.mp scoreOk
    exact tail (balances := unslashedBalancesOf state (some members))
      (by simp [scoreBalances, pq, read]) rest
  · rename_i notPq
    obtain ⟨balances, read, rest⟩ := bind_ok_iff.mp scoreOk
    have listOk := unslashedActiveBalances_ok
      (AttestingSetHeld.of_lt (Nat.lt_of_not_le notPq) state _)
    exact tail (balances := balances)
      (by simpa [scoreBalances, notPq] using
        Except.ok.inj ((mapError_ok_iff.mp read).symm.trans listOk)) rest

/-- The proposer score rises by at most the bound that its stake's rise allows. -/
private theorem score_sub_le {before after : BeaconState preset fork} {score sourceScore : Gwei}
    {rise : ℕ} (scoreOk : computeProposerScore config after = .ok score)
    (sourceScoreOk : computeProposerScore config before = .ok sourceScore)
    (stakeLe : scoreStake after ≤ scoreStake before + rise) :
    score.toNat - sourceScore.toNat ≤ scoreRiseBound preset config rise := by
  obtain ⟨total, weight, product, totalEq, weightOk, productOk, rfl⟩ := score_total scoreOk
  obtain ⟨total', weight', product', totalEq', weightOk', productOk', rfl⟩ :=
    score_total sourceScoreOk
  obtain ⟨slotsNe, weightEq⟩ := divChecked_ok_iff.mp weightOk
  obtain ⟨-, weightEq'⟩ := divChecked_ok_iff.mp weightOk'
  obtain ⟨-, productEq⟩ := mulChecked_ok_iff.mp productOk
  obtain ⟨-, productEq'⟩ := mulChecked_ok_iff.mp productOk'
  unfold scoreRiseBound
  rw [UInt64.toNat_div, UInt64.toNat_div, productEq, productEq', weightEq, weightEq']
  change _ / 100 - _ / 100 ≤ _
  set slots := preset.SLOTS_PER_EPOCH.toNat
  set boost := config.PROPOSER_SCORE_BOOST.toNat
  have slotsPos : 0 < slots := Nat.pos_of_ne_zero fun zero => slotsNe (UInt64.toNat_inj.mp zero)
  -- The total rises by at most the stake's rise, and its quotient by one more than the rise's.
  have totalLe : total.toNat ≤ total'.toNat + rise := by
    rw [totalEq, totalEq']
    exact max_le (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
      (stakeLe.trans (Nat.add_le_add_right (le_max_right _ _) _))
  have quotientLe : total.toNat / slots ≤ total'.toNat / slots + (rise / slots + 1) := by
    refine (Nat.div_le_div_right totalLe).trans ?_
    rw [Nat.add_div slotsPos]
    split <;> omega
  have productLe : total.toNat / slots * boost ≤
      total'.toNat / slots * boost + (rise / slots + 1) * boost := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ quotientLe
  omega

/-- Separate bounds give the drift reserve.

They bound the honest fall, the window rise and the score's stake rise. -/
theorem runDriftReserve_of_within {source : BeaconState preset fork} {fall rise scoreRise : ℕ}
    (falls : RunFallWithin (config := config) (checks := checks) (J := J) source fall)
    (rises : RunRiseWithin (config := config) (checks := checks) (J := J) source rise)
    (scoreRises : RunScoreRiseWithin (config := config) (checks := checks) (J := J) source
      scoreRise) :
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      (3 * fall + rise + scoreRiseBound preset config scoreRise) := by
  intro store state score sourceScore read run gap clean scoreOk sourceScoreOk p honest
  have fallLe := falls store state read run gap clean p honest
  have scoreLe := score_sub_le scoreOk sourceScoreOk (scoreRises state run gap clean)
  refine ⟨by omega, fun W windowSet sourceRead => ?_⟩
  have riseLe := rises store state run gap clean W windowSet sourceRead
  omega

/-- Before PQ the score's stake rises by at most a bound on the active rise. -/
theorem runScoreRiseWithin_of_lt (before : fork < .pq) {source : BeaconState preset fork}
    {rise : ℕ}
    -- Each position of each registry that the runs reach within four epochs fits a 64-bit index.
    (indexable : ∀ state : BeaconState preset fork,
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
      state.RegistryIndexable)
    -- Within four epochs, the active stake rises by at most `rise`.
    (rises : ∀ state : BeaconState preset fork,
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
      (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
      activeRise source state ≤ rise) :
    RunScoreRiseWithin (config := config) (checks := checks) (J := J) source rise := by
  intro state run gap clean
  have stakeLe := scoreStake_le_add_activeRise before
    (indexable source ⟨.nil⟩ (Nat.le_add_right _ _)) (indexable state run gap)
    run.some.slashedPersistence
  have riseLe := rises state run gap clean
  omega

/-! ## Activity is fixed within the seed lookahead, before PQ

A run's activations and exits land after the source's epoch plus `MAX_SEED_LOOKAHEAD`.

With a lookahead of at least four, the source fixes who is active in each state the reserve reads.

What remains is the change of the effective balances of the validators active at both ends.

From PQ the attesting sets are redrawn every epoch.

The fall and rise below read them instead. -/

/-- Stake of the source whose activation is scheduled within `epochs` epochs after it. -/
def activationReserveWithin (source : BeaconState preset fork) (epochs : ℕ) : ℕ :=
  ∑ i ∈ Finset.range source.validators.data.size with
      (source.validators.data[i]?).any fun v =>
        decide ((getCurrentEpoch source).toNat < v.activationEpoch.toNat) &&
          decide (v.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs),
    balanceAt source i

/-- The effective balance of an unslashed active validator, and zero otherwise.

Before PQ every store weighs a voter of fork choice so (`voterBalanceAt_of_lt`). -/
def unslashedActiveBalanceAt (state : BeaconState preset fork) (v : ValidatorIndex) : ℕ :=
  if v ∈ ((unslashedActiveList state).map (·.1)).toFinset then balanceAt state v.toNat else 0

/-- Before PQ every store weighs a voter by its unslashed active balance. -/
theorem voterBalanceAt_of_lt (before : fork < .pq) (store : Store preset fork)
    (state : BeaconState preset fork) (v : ValidatorIndex) :
    voterBalanceAt (config := config) store state v = unslashedActiveBalanceAt state v := by
  obtain ⟨balances, read⟩ :=
    Store.forkChoiceBalances_exists_of_lt before state
  have listed : balances = unslashedActiveList state := by
    rw [Store.forkChoiceBalances_of_lt before, unslashedActiveBalances_ok
      (AttestingSetHeld.of_lt before state _)] at read
    exact (Except.ok.inj read).symm
  simp only [voterBalanceAt, unslashedActiveBalanceAt, read, Except.toOption, Option.getD_some,
    listed]

/-- An assumption on the runs from a source, before PQ:

honest validators active later lose at most `fall`.

It asks of the same states as the drift reserve, for any set of honest validators.

Each counts the fall of its effective balance from its unslashed active balance at the source.

A validator inactive in the later state counts nothing here.

Nor does one not unslashed and active at the source: its activation is charged elsewhere. -/
def RunBalanceFallWithin (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
    stake (fun v => if isActiveAt state (getCurrentEpoch state) v.toNat then
      unslashedActiveBalanceAt source v - balanceAt state v.toNat else 0) p ≤ fall

/-- An assumption on the runs from a source, before PQ.

By it, unslashed active positions rise by at most `rise`.

It asks of the same states as the drift reserve.

Each position active and unslashed in the later state counts the rise of its effective balance.

The rise is over the effective balance at the source, active or not.

A position absent from the source rises from zero. -/
def RunBalanceRiseWithin (source : BeaconState preset fork) (rise : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∑ i ∈ Finset.range state.validators.data.size,
      (if (state.validators.data[i]?).any (!·.slashed) then
        attestingBalanceAt state i - balanceAt source i else 0) ≤ rise

/-- An assumption on the runs from a source: slashed active positions rise by at most `rise`.

It asks of the same states as the drift reserve.

Each position active and slashed in the later state counts the rise of its effective balance.

It may be slashed at the source already; honest validators are unslashed in the later state.

The rise is over the effective balance at the source, as in the unslashed rise.

The window weights count these positions, but the unslashed stake does not. -/
def RunSlashedRiseWithin (source : BeaconState preset fork) (rise : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∑ i ∈ Finset.range state.validators.data.size,
      (if (state.validators.data[i]?).any (·.slashed) then
        attestingBalanceAt state i - balanceAt source i else 0) ≤ rise

/-- A run between two states of one fork is a run step. -/
private theorem runKept_of_chainSteps {s t : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, s⟩ ⟨fork, t⟩) :
    RunKept s t := by
  generalize last : (⟨fork, t⟩ : ForkedBeaconState preset) = y at steps
  induction steps generalizing t with
  | refl =>
    simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at last
    subst last
    exact .refl _
  | tail rest step ih =>
    subst last
    obtain ⟨m, rfl⟩ := fork_eq_of_chainSteps rest step
    rcases ChainStep.slot_or_block step with slot | ⟨_, _, block⟩
    · exact (ih rfl).trans (runKept_advanceSlot slot)
    · exact (ih rfl).trans (runKept_processBlock block)

/-- Before PQ, a position attests at an epoch when its validator is active. -/
private theorem any_attestingAtPosition_lt (early : fork < .pq) (state : BeaconState preset fork)
    (epoch : Epoch) (i : ℕ) :
    (state.validators.data[i]?).any (attestingAtPosition state epoch i) =
      isActiveAtFork state epoch i := by
  have off : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt early
  cases found : state.validators.data[i]? <;>
    simp [attestingAtPosition, off, isActiveAtFork, isActiveValidatorAtFork, found]

/-- Take a run from the source to a state up to four epochs on.

Before PQ the run keeps who is active at the epoch of that state. -/
private theorem activeKept_four (early : fork < .pq) {source state : BeaconState preset fork}
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (run : Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩))
    (gap : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4) :
    getCurrentEpoch source ≤ getCurrentEpoch state ∧ ∀ i,
      (state.validators.data[i]?).any (attestingAtPosition state (getCurrentEpoch state) i) =
        (source.validators.data[i]?).any
          (attestingAtPosition source (getCurrentEpoch state) i) := by
  have kept := runKept_of_chainSteps run.some.chainSteps
  refine ⟨kept.later, fun i => ?_⟩
  have fixed : getCurrentEpoch state ≤ activityFixedEpoch source := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := (getCurrentEpoch state).toNat_lt
    omega
  rw [any_attestingAtPosition_lt early, any_attestingAtPosition_lt early]
  exact kept.active early _ fixed i

/-- Take a seed lookahead of at least four.

Before PQ it bounds the honest fall by exits plus the effective fall.

Each position of the source's registry must fit a 64-bit index.

The window's epochs must stay below `FAR_FUTURE_EPOCH`, so that a scheduled exit is a set one. -/
theorem runFallWithin_of_balanceFall (early : fork < .pq) {source : BeaconState preset fork}
    {fall : ℕ} (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (indexable : source.RegistryIndexable)
    (room : (getCurrentEpoch source).toNat + 4 < 2 ^ 64 - 1)
    (falls : RunBalanceFallWithin (config := config) (checks := checks) (J := J) source fall) :
    RunFallWithin (config := config) (checks := checks) (J := J) source
      (exitReserveWithin source 4 + fall) := by
  intro store state _ run gap clean p honest
  simp only [voterBalanceAt_of_lt (config := config) early]
  have off : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt early
  obtain ⟨later, kept⟩ := activeKept_four early lookahead run gap
  set exiting := {v ∈ activeVoters source | (source.validators.data[v.toNat]?).any fun validator =>
      validator.exitEpoch != FAR_FUTURE_EPOCH &&
        decide ((getCurrentEpoch source).toNat < validator.exitEpoch.toNat) &&
        decide (validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + 4)}
  set exit := fun v : ValidatorIndex => if v ∈ exiting then balanceAt source v.toNat else 0
    with exitEq
  set stay := fun v : ValidatorIndex => if isActiveAt state (getCurrentEpoch state) v.toNat then
    unslashedActiveBalanceAt source v - balanceAt state v.toNat else 0 with stayEq
  have stays : stake stay p ≤ fall := falls state run gap clean p honest
  -- Each honest validator falls by its scheduled exit, or by its effective fall.
  have pointwise : ∀ v ∈ p,
      unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v ≤ exit v + stay v := by
    intro v member
    by_cases counted : v ∈ ((unslashedActiveList source).map (·.1)).toFinset
    swap
    · simp [unslashedActiveBalanceAt, counted]
    obtain ⟨a, found, active, -⟩ :=
      (mem_unslashedActiveBalances_iff indexable).mp (List.mem_toFinset.mp counted)
    cases now : (state.validators.data[v.toNat]?).any
        (attestingAtPosition state (getCurrentEpoch state) v.toNat)
    · -- Inactive later: the source already scheduled its exit, within the window.
      have gone := (kept v.toNat).symm.trans now
      rw [found, Option.any_some, attestingAtPosition_index] at gone
      have inside : v ∈ exiting := by
        rw [Finset.mem_filter]
        refine ⟨List.mem_toFinset.mpr (mem_getActiveValidatorIndices_of_attesting found active),
          ?_⟩
        rw [UInt64.le_iff_toNat_le] at later
        have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        simp only [isAttestingAtFork, off, ↓reduceDIte, isActiveValidator, Bool.and_eq_true,
          Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
          UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at active gone
        simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        refine ⟨⟨fun same => ?_, by omega⟩, by omega⟩
        rw [same, far] at gone active
        omega
      simp only [exitEq, inside, ↓reduceIte, unslashedActiveBalanceAt, counted]
      omega
    · -- Active and unslashed later: it counts its effective balance there.
      cases foundW : state.validators.data[v.toNat]? with
      | none => simp [foundW] at now
      | some w =>
        rw [foundW, Option.any_some, attestingAtPosition_index] at now
        have cleanW : w.slashed = false := by
          simpa [slashedFlagAt, foundW] using clean v (honest v member)
        have still : v ∈ ((unslashedActiveList state).map (·.1)).toFinset :=
          List.mem_toFinset.mpr (mem_unslashedActiveBalances_of_found foundW now cleanW)
        have activeW : isActiveAt state (getCurrentEpoch state) v.toNat = true :=
          isActiveAt_eq_true_iff.mpr ⟨w, foundW, by rwa [isAttestingAtFork_of_lt early] at now⟩
        simp only [stayEq, activeW, ↓reduceIte, unslashedActiveBalanceAt, still]
        omega
  have split : stake (fun v => unslashedActiveBalanceAt source v - unslashedActiveBalanceAt state v)
      p ≤ stake exit p + stake stay p := by
    unfold stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum pointwise
  -- The scheduled exits count each leaving validator once.
  have exits : stake exit p ≤ exitReserveWithin source 4 := by
    unfold exitReserveWithin stake
    refine le_of_le_of_eq (Finset.sum_le_sum_of_ne_zero fun v _ ne => ?_)
      (Finset.sum_congr rfl fun v member => ?_)
    · by_contra out
      exact ne (by rw [exitEq]; exact ite_eq_right out)
    · rw [exitEq]
      exact ite_eq_left member
  omega

/-- The rise of a position over the source splits by its slashed flag in the later state. -/
private theorem rise_le_split (source state : BeaconState preset fork) (i : ℕ) :
    attestingBalanceAt state i - balanceAt source i ≤
      (if (state.validators.data[i]?).any (!·.slashed) then
        attestingBalanceAt state i - balanceAt source i else 0) +
      (if (state.validators.data[i]?).any (·.slashed) then
        attestingBalanceAt state i - balanceAt source i else 0) := by
  cases found : state.validators.data[i]? with
  | none => simp [attestingBalanceAt, found]
  | some v => cases flag : v.slashed <;> simp [flag]

/-- Take a seed lookahead of at least four.

Before PQ it bounds the active rise by joins plus the effective rises.

The effective rises are those of the positions unslashed and slashed in the later state. -/
private theorem activeRise_le_of_balanceRise (early : fork < .pq)
    {source : BeaconState preset fork} {rise slashedRise : ℕ}
    -- The seed lookahead is at least four epochs.
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Within four epochs, the positions unslashed later rise by at most `rise`.
    (rises : RunBalanceRiseWithin (config := config) (checks := checks) (J := J) source rise)
    -- Within four epochs, the positions slashed later rise by at most `slashedRise`.
    (slashedRises : RunSlashedRiseWithin (config := config) (checks := checks) (J := J) source
      slashedRise)
    {state : BeaconState preset fork}
    -- A run leads from the source to the state.
    (run : Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩))
    -- The state is at most four epochs after the source.
    (gap : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4)
    -- No honest validator is slashed in the state.
    (clean : ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) :
    -- The active stake rises by at most the scheduled activations plus the two bounds.
    activeRise source state ≤ activationReserveWithin source 4 + (rise + slashedRise) := by
  have off : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt early
  obtain ⟨later, kept⟩ := activeKept_four early lookahead run gap
  rw [UInt64.le_iff_toNat_le] at later
  set joining := fun i => if (source.validators.data[i]?).any fun v =>
        decide ((getCurrentEpoch source).toNat < v.activationEpoch.toNat) &&
          decide (v.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat + 4) then
      balanceAt source i else 0 with joiningEq
  -- Each active position rises by its effective rise, plus its balance if it joins in between.
  have pointwise : ∀ i ∈ Finset.range state.validators.data.size,
      attestingBalanceAt state i - attestingBalanceAt source i ≤
        joining i + (attestingBalanceAt state i - balanceAt source i) := by
    intro i _
    cases now : (state.validators.data[i]?).any
        (attestingAtPosition state (getCurrentEpoch state) i)
    · simp [attestingBalanceAt, now]
    have was := (kept i).symm.trans now
    cases found : source.validators.data[i]? with
    | none => simp [found] at was
    | some a =>
      rw [found, Option.any_some] at was
      cases before : attestingAtPosition source (getCurrentEpoch source) i a
      · -- Inactive at the source's epoch and active later: it joins in between.
        have joins : joining i = balanceAt source i := by
          rw [joiningEq]
          refine ite_eq_left_iff.mpr fun no => absurd ?_ no
          simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
          simp only [attestingAtPosition, off, ↓reduceIte, isActiveValidator, Bool.and_eq_true,
            Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
            UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at was before
          omega
        simp only [attestingBalanceAt, found, Option.any_some, before]
        omega
      · simp only [attestingBalanceAt, found, Option.any_some, before, ↓reduceIte]
        omega
  have split : activeRise source state ≤
      ∑ i ∈ Finset.range state.validators.data.size, joining i +
        ∑ i ∈ Finset.range state.validators.data.size,
          (attestingBalanceAt state i - balanceAt source i) := by
    unfold activeRise
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum pointwise
  -- The joining positions are positions of the source's registry.
  have joins : ∑ i ∈ Finset.range state.validators.data.size, joining i ≤
      activationReserveWithin source 4 := by
    unfold activationReserveWithin
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum_of_ne_zero fun i _ ne => ?_
    simp only [Finset.mem_range]
    by_contra out
    -- Outside the source's registry the balance is zero.
    have none : source.validators.data[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt out)
    have zero : balanceAt source i = 0 := by simp [balanceAt, none]
    exact ne (by simp only [joiningEq, zero, ite_self])
  -- The effective rise of each position is its unslashed part plus its slashed part.
  have parts : ∑ i ∈ Finset.range state.validators.data.size,
      (attestingBalanceAt state i - balanceAt source i) ≤ rise + slashedRise := by
    refine (Finset.sum_le_sum fun i _ => rise_le_split source state i).trans ?_
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (rises state run gap clean) (slashedRises state run gap clean)
  omega

/-- Take a seed lookahead of at least four.

Before PQ it bounds the window rise by joins plus the effective rises.

The effective rises are those of the positions unslashed and slashed in the later state. -/
theorem runRiseWithin_of_balanceRise (early : fork < .pq) {source : BeaconState preset fork}
    {rise slashedRise : ℕ} (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (rises : RunBalanceRiseWithin (config := config) (checks := checks) (J := J) source rise)
    (slashedRises : RunSlashedRiseWithin (config := config) (checks := checks) (J := J) source
      slashedRise) :
    RunRiseWithin (config := config) (checks := checks) (J := J) source
      (activationReserveWithin source 4 + (rise + slashedRise)) := by
  intro store state run gap clean W _ _
  refine (windowRiseOn_le_windowRise store source state W).trans ?_
  rw [windowRise_of_lt early]
  exact activeRise_le_of_balanceRise early lookahead rises slashedRises run gap clean

/-- With a seed lookahead of at least four, bounds on the effective balances give the reserve.

This holds before PQ; from PQ, `runDriftReserve_of_pq` gives the reserve. -/
theorem runDriftReserve_of_balances
    -- The fork is before PQ.
    (early : fork < .pq) {source : BeaconState preset fork}
    -- The bounds on the fall, on the unslashed rise and on the slashed rise.
    {fall rise slashedRise : ℕ}
    -- The seed lookahead is at least four epochs.
    (lookahead : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Each position of each registry that the runs reach within four epochs fits a 64-bit index.
    (indexable : ∀ state : BeaconState preset fork,
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
      state.RegistryIndexable)
    (room : (getCurrentEpoch source).toNat + 4 < 2 ^ 64 - 1)
    -- Within four epochs, the honest validators active later lose at most `fall`.
    (falls : RunBalanceFallWithin (config := config) (checks := checks) (J := J) source fall)
    -- Within four epochs, the positions unslashed later rise by at most `rise`.
    (rises : RunBalanceRiseWithin (config := config) (checks := checks) (J := J) source rise)
    -- Within four epochs, the positions slashed later rise by at most `slashedRise`.
    (slashedRises : RunSlashedRiseWithin (config := config) (checks := checks) (J := J) source
      slashedRise) :
    -- The runs keep a drift reserve made of three parts.
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      -- Three times the sum of the source's active stake due to exit in four epochs and the fall.
      (3 * (exitReserveWithin source 4 + fall) +
        -- The stake of the source's activations due within four epochs, plus both rises.
        (activationReserveWithin source 4 + (rise + slashedRise)) +
        -- The rise of the proposer score that this rise allows.
        scoreRiseBound preset config (activationReserveWithin source 4 + (rise + slashedRise))) :=
  runDriftReserve_of_within
    (runFallWithin_of_balanceFall early lookahead (indexable source ⟨.nil⟩ (Nat.le_add_right _ _))
      room falls)
    (runRiseWithin_of_balanceRise early lookahead rises slashedRises)
    (runScoreRiseWithin_of_lt early indexable fun _ run gap clean =>
      activeRise_le_of_balanceRise early lookahead rises slashedRises run gap clean)

/-! ## The fall of the voters from PQ -/

/-- A member of a voter list whose validator is in the registry and unslashed is counted. -/
private theorem mem_unslashedBalancesOf_of_mem {state : BeaconState preset fork}
    {indices : List ValidatorIndex} {v : ValidatorIndex} {validator : Validator}
    (found : state.validators.data[v.toNat]? = some validator) (clean : validator.slashed = false)
    (member : v ∈ indices) :
    v ∈ (unslashedBalancesOf state (some indices)).map (·.1) := by
  have lt := (Array.getElem?_eq_some_iff.mp found).1
  simp only [List.mem_map, unslashedBalancesOf_eq, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists]
  refine ⟨v, validator.effectiveBalance, ⟨validator, v.toNat, ?_, ?_, ?_⟩, rfl⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using found)
  · simp only [Option.map_some, Array.getD_eq_getD_getElem?, getElem?_markIndices, lt,
      ↓reduceIte, Option.getD_some, List.any_eq_true, beq_iff_eq, clean, Bool.not_false,
      Bool.and_true]
    exact ⟨v, member, rfl⟩
  · simp [Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- Take an unslashed voter that a store counts in the source and not in a later state of a run.

From PQ the fork choice counts the core alone, so the state's core omits it. -/
private theorem omitted_of_dropped (pq : .pq ≤ fork)
    -- The state can follow the source by slots and blocks.
    {source state : BeaconState preset fork} (kept : RunKept source state)
    {balances : List (ValidatorIndex × Gwei)}
    -- The voters of fork choice in the state, with their balances, are `balances`.
    (stateRead : Store.forkChoiceBalances state = .ok balances)
    -- Each registry position of the source fits a 64-bit index.
    (sourceIndexable : source.RegistryIndexable) {v : ValidatorIndex}
    -- The validator `v` is a voter of fork choice in the source.
    (counted : v ∈ ((Store.forkChoiceBalances source).toOption.getD []).map (·.1))
    -- It is not slashed in the state.
    (unslashed : (slashedFlagAt state v.toNat).getD false = false)
    -- It is not a voter of fork choice in the state.
    (dropped : v ∉ balances.map (·.1)) :
    -- The attesting set of the source at its epoch is `now`.
    ∃ now final, getAttestingSet source pq (getCurrentEpoch source) = .ok now ∧
      -- The attesting set of the state at its epoch is `final`.
      getAttestingSet state pq (getCurrentEpoch state) = .ok final ∧
      -- The validator `v` is in the core of `now`, and not in that of `final`.
      v ∈ now.core.data.toList ∧ v ∉ final.core.data.toList := by
  -- The source counts the voter, so its read succeeded and names it.
  cases sourceRead : Store.forkChoiceBalances source with
  | error => simp [Except.toOption, sourceRead] at counted
  | ok sourceBalances =>
  simp only [sourceRead, Except.toOption, Option.getD_some] at counted
  rcases EthLib.Consensus.Store.forkChoiceBalances_ok_cases sourceRead with ⟨notPq, -⟩ |
    ⟨_, sourceIndices, sourceIndicesOk, rfl⟩
  · exact absurd pq notPq
  obtain ⟨sourceValidator, sourceFound, -, sourceMember⟩ :=
    EthLib.Consensus.Store.mem_unslashedBalancesOf sourceIndexable counted
  rcases EthLib.Consensus.Store.forkChoiceBalances_ok_cases stateRead with ⟨notPq, -⟩ |
    ⟨_, stateIndices, stateIndicesOk, rfl⟩
  · exact absurd pq notPq
  -- The voter is in the later registry and unslashed there, so it left the state's indices.
  have inside : v.toNat < state.validators.data.size :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp sourceFound).1 kept.grows
  have stateFound : state.validators.data[v.toNat]? = some state.validators.data[v.toNat] :=
    Array.getElem?_eq_getElem inside
  have clean : state.validators.data[v.toNat].slashed = false := by
    simpa [slashedFlagAt, stateFound] using unslashed
  have notIn : v ∉ stateIndices := fun member =>
    dropped (mem_unslashedBalancesOf_of_mem stateFound clean member)
  -- From PQ both reads are cores of the current epoch.
  obtain ⟨now, nowOk, rfl⟩ := getForkChoiceIndices_cases pq sourceIndicesOk
  obtain ⟨final, finalOk, rfl⟩ := getForkChoiceIndices_cases pq stateIndicesOk
  exact ⟨now, final, nowOk, finalOk, sourceMember, notIn⟩

/-- An assumption on the runs from a source:

take any state that the runs reach within four epochs.

By it, honest validators lose at most `fall` of effective balance, each on its own. -/
def RunHonestBalanceFallWithin (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
    stake (fun v => balanceAt source v.toNat - balanceAt state v.toNat) p ≤ fall

/-- The source's core voters that a later state's core omits, when both cores read; else none. -/
private def coreOmittedSet (pq : .pq ≤ fork) (source state : BeaconState preset fork) :
    Finset ValidatorIndex :=
  match getAttestingSet source pq (getCurrentEpoch source),
    getAttestingSet state pq (getCurrentEpoch state) with
  | .ok now, .ok final => {v ∈ now.core.data.toList.toFinset | v ∉ final.core.data.toList}
  | _, _ => ∅

/-- **The honest voters' fall from PQ.**

Take an honest voter that a store counts in the source.

It either keeps its count, and falls by its effective balance, or the later state's core omits it.

`Run.coreOmitted_le_four` bounds those omissions.

The ring holds three epochs written one ahead, and the source holds its set of the next epoch.

The window's epochs fit 64 bits, and the run reserves of the window bound the updates. -/
theorem runFallWithin_of_pq (pq : .pq ≤ fork) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) {source : BeaconState preset fork}
    -- The source's registry is within its limit.
    (sourceWithin : source.RegistryWithinLimit)
    -- The source holds its attesting set of the next epoch.
    (nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 4 < 2 ^ 64)
    {opening churn departed updateFall fall : ℕ}
    -- Each core update in the source's epoch or the two after it opens with at most `opening`.
    (openings : RunCoreOpeningWithin config checks source opening)
    -- Each of those updates has a churn of at most `churn`.
    (churns : RunCoreChurnWithin config checks source churn)
    -- At each of them, the core stake that left the candidates is at most `departed`.
    (departs : RunCoreDepartedWithin config checks source departed)
    -- At each of them, the source's window voters have lost at most `updateFall`.
    (updateFalls : RunUpdateFallWithin config checks source updateFall)
    -- Within four epochs, any set of honest validators loses at most `fall` of effective balance.
    (falls : RunHonestBalanceFallWithin (config := config) (checks := checks) (J := J) source
      fall)
    -- The source's attesting sets are within their sizes and repeat no member.
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    -- The honest fall is at most the core turnover, three update budgets and `fall`.
    RunFallWithin (config := config) (checks := checks) (J := J) source
      (coreTurnoverNext source + 3 * (opening + churn + 2 * departed + updateFall) + fall) := by
  intro store state ⟨balances, read⟩ run gap clean p honest
  have kept := runKept_of_chainSteps run.some.chainSteps
  have low := UInt64.le_iff_toNat_le.mp kept.later
  set C := coreOmittedSet pq source state
  -- Each honest voter falls by its effective balance, or is omitted.
  have pointwise : ∀ v ∈ p, voterBalanceAt (config := config) store source v -
      voterBalanceAt (config := config) store state v ≤
      (if v ∈ C then balanceAt source v.toNat else 0) +
        (balanceAt source v.toNat - balanceAt state v.toNat) := by
    intro v member
    unfold voterBalanceAt
    split
    · rename_i counted
      have counted' := List.mem_toFinset.mp counted
      simp only [read, Except.toOption, Option.getD_some]
      split
      · omega
      · rename_i dropped
        have dropped' : v ∉ balances.map (·.1) := fun mem => dropped (List.mem_toFinset.mpr mem)
        obtain ⟨nowSet, final, nowOk, finalOk, inNow, notFinal⟩ := omitted_of_dropped pq kept read
          sourceWithin.indexable counted' (clean v (honest v member)) dropped'
        have : v ∈ C := by
          simp only [C, coreOmittedSet, nowOk, finalOk, Finset.mem_filter, List.mem_toFinset]
          exact ⟨inNow, notFinal⟩
        simp only [this, ↓reduceIte]
        omega
    · omega
  have summed : stake (fun v => voterBalanceAt (config := config) store source v -
      voterBalanceAt (config := config) store state v) p ≤
      stake (fun v => balanceAt source v.toNat) C +
        stake (fun v => balanceAt source v.toNat - balanceAt state v.toNat) p := by
    refine (Finset.sum_le_sum pointwise).trans ?_
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add_right ?_ _
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset fun v mem => (Finset.mem_filter.mp mem).2
  -- The core bound pays for the omitted core voters, when both cores read.
  have core : stake (fun v => balanceAt source v.toNat) C ≤
      coreTurnoverNext source + 3 * (opening + churn + 2 * departed + updateFall) := by
    simp only [C, coreOmittedSet]
    split
    · rename_i now final nowOk finalOk
      obtain ⟨next, nextOk⟩ := nextHeld
      exact Run.coreOmitted_le_four lookahead three pq run.some nowOk nextOk finalOk low
        (by omega) room openings churns departs updateFalls sized nodup
    · simp [stake]
  have effective := falls state run gap clean p honest
  omega

/-! ## The window rise from PQ

A store counts a position of a later state that it did not count in the source in one of two ways.

Outside the source union `windowVoters`, the position arrives and pays its full later weight.

Inside the union, a stale store read the source's core of `c` alone.

The position's source balance then lies in the orbit of `c` or of `c + 1`.

Or it lies in the core entrants of `c + 1`.

So the position pays only its rise.

A fresh source counts the whole union, and pays nothing there. -/

/-- The stake of the source's core of `c + 1` outside its core of `c`, read at the source:

0 before PQ, and 0 when the source does not hold both sets.

The entrant twin of `coreTurnoverNext`. -/
def coreEntryNext (source : BeaconState preset fork) : ℕ :=
  if pq : .pq ≤ fork then
    match getAttestingSet source pq (getCurrentEpoch source),
      getAttestingSet source pq (getCurrentEpoch source + 1) with
    | .ok now, .ok next =>
      stake (fun v => balanceAt source v.toNat)
        {v ∈ next.core.data.toList.toFinset | v ∉ now.core.data.toList}
    | _, _ => 0
  else 0

/-- What a stale read of the source leaves out of the source union, at the source's balances:

the orbits of `c` and `c + 1` and the core entrants of `c + 1`. 0 before PQ. -/
def staleCharge (source : BeaconState preset fork) : ℕ :=
  orbitStakeAt source (getCurrentEpoch source) +
    orbitStakeAt source (getCurrentEpoch source + 1) + coreEntryNext source

set_option linter.unusedVariables false in
/-- From PQ, whether a store reads a position as a voter of fork choice in a state:

raw `getForkChoiceIndices`, as the window weight reads it. -/
def readsVoterAt {config : Config} (pq : .pq ≤ fork) (_store : Store preset fork)
    (state : BeaconState preset fork) (i : ℕ) : Bool :=
  ((getForkChoiceIndices state pq).toOption.getD []).any (·.toNat == i)

/-- An assumption on the runs from a source:

take a window's member positions that a store reads as voters in a reached state.

From PQ, those outside the source union weigh at most `arrive` there.

It asks of the same states as the drift reserve, in every store. -/
def RunArrivalsWithin (source : BeaconState preset fork) (arrive : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork) (store : Store preset fork) (state : BeaconState preset fork) W,
    WindowSet (config := config) store W →
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∑ i ∈ W, (if readsVoterAt (config := config) pq store state i = true ∧
        i ∉ (windowVoters source).image (·.toNat) then balanceAt state i else 0) ≤ arrive

/-- An assumption on the runs from a source:

take a window's member positions in the source union.

Take those that a store reads as voters in a reached state.

From PQ they rise by at most `rise` over their source balance, each on its own.

Arrivals pay in `RunArrivalsWithin` instead, so no rise counts twice. -/
def RunVoterRiseWithin (source : BeaconState preset fork) (rise : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork) (store : Store preset fork) (state : BeaconState preset fork) W,
    WindowSet (config := config) store W →
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    ∑ i ∈ W, (if readsVoterAt (config := config) pq store state i = true ∧
        i ∈ (windowVoters source).image (·.toNat)
      then balanceAt state i - balanceAt source i else 0) ≤ rise

/-- An assumption on the runs from a source:

take a window's member positions that a store reads as voters in a reached state.

Take those in the source union and not in the source.

From PQ their source stake weighs at most `stale`.

A fresh read of the source counts the whole union, so this is zero there.

It is also zero when a stale core is unchanged.

`staleCharge` is one sufficient bound (`runStaleWithin_of_staleCharge`). -/
def RunStaleWithin (source : BeaconState preset fork) (stale : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork) (store : Store preset fork) (state : BeaconState preset fork) W,
    WindowSet (config := config) store W →
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    (∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false) →
    (∃ indices, getForkChoiceIndices source pq = .ok indices) →
    ∑ i ∈ W, (if readsVoterAt (config := config) pq store state i = true ∧
        readsVoterAt (config := config) pq store source i = false ∧
        i ∈ (windowVoters source).image (·.toNat) then balanceAt source i else 0) ≤ stale

/-- From PQ, the window balance is the balance of a position the store reads, else zero. -/
private theorem windowBalanceAt_pq (pq : .pq ≤ fork) (store : Store preset fork)
    (state : BeaconState preset fork) (i : ℕ) :
    windowBalanceAt (config := config) store state i =
      if readsVoterAt (config := config) pq store state i = true then balanceAt state i
      else 0 := by
  unfold windowBalanceAt readsVoterAt
  rw [dite_eq_left pq]

/-- Take a sum over positions whose nonzero terms sit at indices of a set.

Let each such term be at most the source balance.

Then the sum is at most the set's source stake. -/
private theorem sum_le_stake_of_cover {source : BeaconState preset fork} {f : ℕ → ℕ}
    {S : Finset ℕ} {X : Finset ValidatorIndex}
    (cover : ∀ i ∈ S, f i ≠ 0 → i ∈ X.image (·.toNat)) (le : ∀ i, f i ≤ balanceAt source i) :
    ∑ i ∈ S, f i ≤ stake (fun v => balanceAt source v.toNat) X := by
  have inj : ∀ a ∈ X, ∀ b ∈ X, a.toNat = b.toNat → a = b := fun a _ b _ same =>
    UInt64.toNat_inj.mp same
  calc ∑ i ∈ S, f i ≤ ∑ i ∈ X.image (·.toNat), f i := Finset.sum_le_sum_of_ne_zero cover
    _ ≤ ∑ i ∈ X.image (·.toNat), balanceAt source i := Finset.sum_le_sum fun i _ => le i
    _ = stake (fun v => balanceAt source v.toNat) X := by
      rw [Finset.sum_image inj]
      rfl

/-- Take a store that reads the source.

It counts there no position of the source union outside a set of the stale charge:

each such position lies in the orbit of `c` or `c + 1`, or among the core entrants of `c + 1`.

So the source balances of those positions weigh at most `staleCharge`. -/
private theorem sum_uncounted_le_staleCharge (pq : .pq ≤ fork) {store : Store preset fork}
    {source : BeaconState preset fork} {indices : List ValidatorIndex}
    (sourceOk : getForkChoiceIndices source pq = .ok indices) (S : Finset ℕ) :
    ∑ i ∈ S, (if readsVoterAt (config := config) pq store source i = false ∧
        i ∈ (windowVoters source).image (·.toNat) then balanceAt source i else 0) ≤
      staleCharge source := by
  have le : ∀ i, (if readsVoterAt (config := config) pq store source i = false ∧
      i ∈ (windowVoters source).image (·.toNat) then balanceAt source i else 0) ≤
      balanceAt source i := fun i => by split <;> omega
  -- A position counted nowhere in the union is a member of an index left out of the read.
  have outside : ∀ i, readsVoterAt (config := config) pq store source i = false →
      i ∈ (windowVoters source).image (·.toNat) →
      ∃ v ∈ windowVoters source, v.toNat = i ∧ v ∉ indices := by
    intro i unread member
    obtain ⟨v, inUnion, rfl⟩ := Finset.mem_image.mp member
    refine ⟨v, inUnion, rfl, fun mem => ?_⟩
    simp only [readsVoterAt, sourceOk, Except.toOption, Option.getD_some, List.any_eq_false,
      beq_iff_eq] at unread
    exact unread v mem rfl
  obtain ⟨now, nowOk, rfl⟩ := getForkChoiceIndices_cases pq sourceOk
  -- The source counts its core of `c`.
  have orbitNow := orbitStakeAt_eq pq nowOk
  cases nextRead : getAttestingSet source pq (getCurrentEpoch source + 1) with
  | error =>
    -- Without the set of `c + 1` the union is the set of `c`, so the orbit of `c` covers it.
    refine (sum_le_stake_of_cover (X := now.orbit.data.toList.toFinset) (fun i _ ne => ?_)
      le).trans ?_
    · have chosen : readsVoterAt (config := config) pq store source i = false ∧
          i ∈ (windowVoters source).image (·.toNat) := by
        by_contra no
        exact ne (ite_eq_right_iff.mpr fun yes => absurd yes no)
      obtain ⟨v, inUnion, rfl, notIn⟩ := outside i chosen.1 chosen.2
      refine Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr ?_, rfl⟩
      rcases Finset.mem_union.mp inUnion with current | later
      · rcases (mem_getActiveValidatorIndices_of_held pq nowOk).mp
          (List.mem_toFinset.mp current) with core | orbit
        · exact absurd core notIn
        · exact orbit
      · obtain ⟨_, held, -⟩ := (mem_getActiveValidatorIndices_pq pq).mp
          (List.mem_toFinset.mp later)
        rw [nextRead] at held
        cases held
    · unfold staleCharge
      omega
  | ok nextSet =>
    have orbitNext := orbitStakeAt_eq pq nextRead
    have entry : coreEntryNext source = stake (fun v => balanceAt source v.toNat)
        {v ∈ nextSet.core.data.toList.toFinset | v ∉ now.core.data.toList} := by
      simp only [coreEntryNext, pq, ↓reduceDIte, nowOk, nextRead]
    refine (sum_le_stake_of_cover (X := now.orbit.data.toList.toFinset ∪
        nextSet.orbit.data.toList.toFinset ∪
        {v ∈ nextSet.core.data.toList.toFinset | v ∉ now.core.data.toList})
      (fun i _ ne => ?_) le).trans ?_
    · have chosen : readsVoterAt (config := config) pq store source i = false ∧
          i ∈ (windowVoters source).image (·.toNat) := by
        by_contra no
        exact ne (ite_eq_right_iff.mpr fun yes => absurd yes no)
      obtain ⟨v, inUnion, rfl, notIn⟩ := outside i chosen.1 chosen.2
      refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      rcases Finset.mem_union.mp inUnion with current | later
      · rcases (mem_getActiveValidatorIndices_of_held pq nowOk).mp
          (List.mem_toFinset.mp current) with core | orbit
        · exact absurd core notIn
        · exact .inl (.inl orbit)
      · rcases (mem_getActiveValidatorIndices_of_held pq nextRead).mp
          (List.mem_toFinset.mp later) with core | orbit
        · exact .inr ⟨core, notIn⟩
        · exact .inl (.inr orbit)
    · have union := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
        (now.orbit.data.toList.toFinset ∪ nextSet.orbit.data.toList.toFinset)
        {v ∈ nextSet.core.data.toList.toFinset | v ∉ now.core.data.toList}
      have orbits := stake_union_le (w := fun v : ValidatorIndex => balanceAt source v.toNat)
        now.orbit.data.toList.toFinset nextSet.orbit.data.toList.toFinset
      unfold staleCharge
      omega

/-- The stale charge is a sufficient bound on the stale reserve, at any positions. -/
theorem runStaleWithin_of_staleCharge {source : BeaconState preset fork} :
    RunStaleWithin (config := config) (checks := checks) (J := J) source (staleCharge source) := by
  intro pq store state W _ _ _ _ ⟨indices, sourceOk⟩
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (sum_uncounted_le_staleCharge (config := config) (store := store) pq sourceOk W)
  split
  · rename_i chosen
    simp [chosen.2.1, chosen.2.2]
  · exact Nat.zero_le _

/-- **The window rise from PQ.**

Take a store that reads the source.

Take a window's member position that the store counts in a reached state.

Either it lies outside the source union and pays its later weight as an arrival.

Or it lies in the union and pays its rise.

In that second case, the source's read may have left it out, a stale read of the core.

Then it also pays its source balance from the stale reserve. -/
theorem runRiseWithin_of_pq (pq : .pq ≤ fork) {source : BeaconState preset fork}
    {arrive stale rise : ℕ}
    (arrivals : RunArrivalsWithin (config := config) (checks := checks) (J := J) source arrive)
    (stales : RunStaleWithin (config := config) (checks := checks) (J := J) source stale)
    (rises : RunVoterRiseWithin (config := config) (checks := checks) (J := J) source rise) :
    RunRiseWithin (config := config) (checks := checks) (J := J) source
      (arrive + stale + rise) := by
  intro store state run gap clean W windowSet sourceRead
  have pointwise : ∀ i ∈ W,
      windowBalanceAt (config := config) store state i -
          windowBalanceAt (config := config) store source i ≤
        (if readsVoterAt (config := config) pq store state i = true ∧
            i ∉ (windowVoters source).image (·.toNat) then balanceAt state i else 0) +
          (if readsVoterAt (config := config) pq store state i = true ∧
            readsVoterAt (config := config) pq store source i = false ∧
            i ∈ (windowVoters source).image (·.toNat) then balanceAt source i else 0) +
          (if readsVoterAt (config := config) pq store state i = true ∧
            i ∈ (windowVoters source).image (·.toNat)
            then balanceAt state i - balanceAt source i else 0) := by
    intro i _
    rw [windowBalanceAt_pq pq, windowBalanceAt_pq pq]
    cases readsVoterAt (config := config) pq store state i <;>
      cases readsVoterAt (config := config) pq store source i <;>
      by_cases c : i ∈ (windowVoters source).image (·.toNat) <;> simp [c]
    omega
  have split : windowRiseOn (config := config) store source state W ≤
      ∑ i ∈ W, (if readsVoterAt (config := config) pq store state i = true ∧
            i ∉ (windowVoters source).image (·.toNat) then balanceAt state i else 0) +
        ∑ i ∈ W, (if readsVoterAt (config := config) pq store state i = true ∧
            readsVoterAt (config := config) pq store source i = false ∧
            i ∈ (windowVoters source).image (·.toNat) then balanceAt source i else 0) +
        ∑ i ∈ W, (if readsVoterAt (config := config) pq store state i = true ∧
            i ∈ (windowVoters source).image (·.toNat)
            then balanceAt state i - balanceAt source i else 0) := by
    unfold windowRiseOn
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum pointwise
  have arrived := arrivals pq store state W windowSet run gap clean
  have staled := stales pq store state W windowSet run gap clean (sourceRead pq)
  have rose := rises pq store state W windowSet run gap clean
  omega

/-- **The drift reserve from PQ.**

The honest fall, the window rise and the score's stake rise give the reserve.

`runFallWithin_of_pq` bounds the honest fall.

`runRiseWithin_of_pq` bounds the window rise.

Before PQ, `runDriftReserve_of_balances` gives it. -/
theorem runDriftReserve_of_pq (pq : .pq ≤ fork) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) {source : BeaconState preset fork}
    -- The source's registry is within its limit.
    (sourceWithin : source.RegistryWithinLimit)
    -- The source holds its attesting set of the next epoch.
    (nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    -- The window's epochs fit 64 bits.
    (room : (getCurrentEpoch source).toNat + 4 < 2 ^ 64)
    {opening churn departed updateFall fall arrive stale rise scoreRise : ℕ}
    -- Each core update in the source's epoch or the two after it opens with at most `opening`.
    (openings : RunCoreOpeningWithin config checks source opening)
    -- Each of those updates has a churn of at most `churn`.
    (churns : RunCoreChurnWithin config checks source churn)
    -- At each of them, the core stake that left the candidates is at most `departed`.
    (departs : RunCoreDepartedWithin config checks source departed)
    -- At each of them, the source's window voters have lost at most `updateFall`.
    (updateFalls : RunUpdateFallWithin config checks source updateFall)
    -- Within four epochs, any set of honest validators loses at most `fall` of effective balance.
    (falls : RunHonestBalanceFallWithin (config := config) (checks := checks) (J := J) source
      fall)
    -- The source's attesting sets are within their sizes and repeat no member.
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source)
    -- At a reached state, a window's voters outside the source's weigh at most `arrive` there.
    (arrivals : RunArrivalsWithin (config := config) (checks := checks) (J := J) source arrive)
    -- Window voters that only the reached state counts weighed at most `stale` at the source.
    (stales : RunStaleWithin (config := config) (checks := checks) (J := J) source stale)
    -- The window voters that a reached state counts rise by at most `rise`.
    (rises : RunVoterRiseWithin (config := config) (checks := checks) (J := J) source rise)
    -- The stake that the proposer score totals rises by at most `scoreRise`.
    (scoreRises : RunScoreRiseWithin (config := config) (checks := checks) (J := J) source
      scoreRise) :
    -- The reserve is three times the honest fall, plus the window rise and the score's rise.
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      (3 * (coreTurnoverNext source + 3 * (opening + churn + 2 * departed + updateFall) + fall) +
        (arrive + stale + rise) + scoreRiseBound preset config scoreRise) :=
  runDriftReserve_of_within
    (runFallWithin_of_pq pq lookahead three sourceWithin nextHeld room openings churns departs
      updateFalls falls sized nodup)
    (runRiseWithin_of_pq pq arrivals stales rises) scoreRises

end EthLib.Consensus.Models.Network
