module

public import EthLib.Consensus.Proofs.DirectSafety.CoreDriftGain
public import EthLib.Consensus.Proofs.DirectSafety.CoreRise
public import EthLib.Consensus.Proofs.DirectSafety.Drift
public import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# Proofs: the drift of a state at PQ, read from the core

From PQ the FFG voters of a state are the core of its current set (r1015 §4c, step 2).

This file reads the terms of `stateDrift` as stakes of validator indices in those cores.

Distinct keys and the registry prefix of a run let each key stand for one index.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models Models.Network

variable {preset : Preset} {fork : Fork}

/-- At PQ the FFG voters of a state are the core of its set of the current epoch. -/
theorem justificationKeys_of_held (pq : .pq ≤ fork) {s : BeaconState preset fork}
    {set : AttestingSet preset} (held : getAttestingSet s pq (getCurrentEpoch s) = .ok set) :
    justificationKeys s = keysAt s set.core.data.toList := by
  simp [justificationKeys, justificationVoters, pq, held]

/-- The effective balance read at a position of the registry. -/
theorem effectiveBalanceNat_of_found {s : BeaconState preset fork} {i : ValidatorIndex}
    {v : Validator} (found : s.validators.data[i.toNat]? = some v) :
    effectiveBalanceNat s i = v.effectiveBalance.toNat := by
  unfold effectiveBalanceNat effectiveBalanceAt getValidator
  rw [found]
  rfl

/-- **The reference loss at PQ, by index.**

The keys of the reference are those of the core of `x`'s current epoch.

A key that leaves every recent core of `y` costs its stake at `x`.

Its index is then outside the current core of `y`.

A key that stays costs its fall from `x` to `y`. -/
theorem referenceLoss_le_core (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (uniqueX : PubkeysDistinct x) (uniqueY : PubkeysDistinct y)
    (kept : validatorKeys x <+: validatorKeys y) {now current : AttestingSet preset}
    (nowOk : getAttestingSet x pq (getCurrentEpoch x) = .ok now)
    (currentOk : getAttestingSet y pq (getCurrentEpoch y) = .ok current)
    (inside : ∀ i ∈ now.core.data.toList, i.toNat < x.validators.data.size) :
    referenceLoss ⟨fork, x⟩ ⟨fork, y⟩ ≤
      stake (fun v => balanceAt x v.toNat)
          (now.core.data.toList.toFinset.filter (· ∉ current.core.data.toList)) +
        ∑ v ∈ now.core.data.toList.toFinset.filter (· ∈ current.core.data.toList),
          (effectiveBalanceNat x v - effectiveBalanceNat y v) := by
  classical
  -- The charge of one key, zero when it is slashed at `y`.
  let charge : BLSPubkey → ℕ := fun k => if ¬ SlashedAt y k then
    effectiveWeight x k - supported (recentRefKeys y) (effectiveWeight y) k else 0
  have first : referenceLoss ⟨fork, x⟩ ⟨fork, y⟩ ≤
      ∑ k ∈ keysAt x now.core.data.toList, charge k := by
    unfold referenceLoss refKeys
    dsimp only
    rw [justificationKeys_of_held pq nowOk, Finset.filter_filter]
    calc _ ≤ ∑ k ∈ (keysAt x now.core.data.toList).filter (¬ SlashedAt y ·),
          (effectiveWeight x k - supported (recentRefKeys y) (effectiveWeight y) k) :=
          Finset.sum_le_sum_of_subset fun k member => by
            simp only [Finset.mem_filter] at member ⊢
            exact ⟨member.1, member.2.2⟩
      _ = _ := Finset.sum_filter _ _
  rw [keys_sum x _ uniqueX inside charge] at first
  refine first.trans ?_
  unfold stake
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i member => ?_
  have small := inside i (List.mem_toFinset.mp member)
  obtain ⟨v, found⟩ : ∃ v, x.validators.data[i.toNat]? = some v :=
    ⟨_, Array.getElem?_eq_getElem small⟩
  obtain ⟨later, laterFound, key⟩ := validators_getElem?_of_validatorKeys_prefix kept found
  have weightX : effectiveWeight x v.pubkey = v.effectiveBalance.toNat :=
    effectiveWeight_of_member uniqueX (by simpa using Array.mem_of_getElem? found)
  have weightY : effectiveWeight y v.pubkey = later.effectiveBalance.toNat := by
    rw [← key]
    exact effectiveWeight_of_member uniqueY (by simpa using Array.mem_of_getElem? laterFound)
  have balanceX : balanceAt x i.toNat = v.effectiveBalance.toNat := by
    rw [← effectiveBalanceNat_eq_balanceAt, effectiveBalanceNat_of_found found]
  rw [found, effectiveBalanceNat_of_found found, effectiveBalanceNat_of_found laterFound,
    balanceX]
  simp only [Option.map_some, Option.getD_some, charge]
  by_cases slashed : SlashedAt y v.pubkey
  · simp [slashed]
  · simp only [slashed, not_false_eq_true, ↓reduceIte, supported, weightX, weightY]
    by_cases recent : v.pubkey ∈ recentRefKeys y
    · simp only [recent, ↓reduceIte]
      split <;> simp_all
    · -- A key outside the recent cores of `y` is outside its current core.
      have out : i ∉ current.core.data.toList := fun core => recent (by
        unfold recentRefKeys
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, slashed⟩
        rw [justificationKeys_of_held pq currentOk]
        simp only [keysAt, List.mem_toFinset, List.mem_filterMap]
        exact ⟨i, core, by simp [laterFound, key]⟩)
      simp [recent, out]

/-- The keys at two lists of indices are the keys at each. -/
theorem keysAt_append {s : BeaconState preset fork} (one two : List ValidatorIndex) :
    keysAt s (one ++ two) = keysAt s one ∪ keysAt s two := by
  classical
  simp [keysAt, List.filterMap_append, List.toFinset_append]

/-- With distinct keys, a slashed key at a position names its validator, which is slashed. -/
theorem slashed_of_slashedAt {s : BeaconState preset fork} (unique : PubkeysDistinct s)
    {i : ℕ} {v : Validator} (found : s.validators.data[i]? = some v)
    (slashed : SlashedAt s v.pubkey) : v.slashed = true := by
  obtain ⟨u, member, key, flag⟩ := slashed
  have present : v ∈ s.validators.data.toList := by simpa using Array.mem_of_getElem? found
  rw [← List.inj_on_of_nodup_map unique member present key]
  exact flag

/-- **The reference gain at PQ, by index.**

The recent keys of `y` are those of its current and previous cores, unslashed.

An index of those cores outside the core of `x` costs its stake at `y`.

An index also in the core of `x` costs its rise from `x` to `y`.

Its key is unslashed at `x`, since a slashed flag stays set along a run. -/
theorem referenceGain_le_core (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (uniqueX : PubkeysDistinct x) (uniqueY : PubkeysDistinct y)
    (kept : validatorKeys x <+: validatorKeys y) (persists : SlashedPersistence x y)
    {now current previous : AttestingSet preset}
    (nowOk : getAttestingSet x pq (getCurrentEpoch x) = .ok now)
    (currentOk : getAttestingSet y pq (getCurrentEpoch y) = .ok current)
    (previousOk : getAttestingSet y pq (getPreviousEpoch y) = .ok previous)
    (insideX : ∀ i ∈ now.core.data.toList, i.toNat < x.validators.data.size)
    (insideY : ∀ i ∈ current.core.data.toList ++ previous.core.data.toList,
      i.toNat < y.validators.data.size) :
    referenceGain ⟨fork, x⟩ ⟨fork, y⟩ ≤
      stake (effectiveBalanceNat y)
          ((current.core.data.toList ++ previous.core.data.toList).toFinset.filter
            (· ∉ now.core.data.toList)) +
        ∑ v ∈ (current.core.data.toList ++ previous.core.data.toList).toFinset.filter
            (· ∈ now.core.data.toList),
          (effectiveBalanceNat y v - effectiveBalanceNat x v) := by
  classical
  let charge : BLSPubkey → ℕ := fun k => if ¬ SlashedAt y k then
    effectiveWeight y k - supported (refKeys x) (effectiveWeight x) k else 0
  have first : referenceGain ⟨fork, x⟩ ⟨fork, y⟩ ≤
      ∑ k ∈ keysAt y (current.core.data.toList ++ previous.core.data.toList), charge k := by
    unfold referenceGain recentRefKeys
    dsimp only
    have voters : justificationVoters y (getPreviousEpoch y) = previous.core.data.toList := by
      simp [justificationVoters, pq, previousOk]
    rw [justificationKeys_of_held pq currentOk, voters, ← keysAt_append, Finset.sum_filter]
  rw [keys_sum y _ uniqueY insideY charge] at first
  refine first.trans ?_
  unfold stake
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i member => ?_
  have small := insideY i (List.mem_toFinset.mp member)
  obtain ⟨later, laterFound⟩ : ∃ v, y.validators.data[i.toNat]? = some v :=
    ⟨_, Array.getElem?_eq_getElem small⟩
  have weightY : effectiveWeight y later.pubkey = later.effectiveBalance.toNat :=
    effectiveWeight_of_member uniqueY (by simpa using Array.mem_of_getElem? laterFound)
  rw [laterFound, effectiveBalanceNat_of_found laterFound]
  simp only [Option.map_some, Option.getD_some, charge]
  by_cases slashed : SlashedAt y later.pubkey
  · simp [slashed]
  simp only [slashed, not_false_eq_true, ↓reduceIte, supported, weightY]
  by_cases inNow : i ∈ now.core.data.toList
  · -- The index holds the same key at `x`, unslashed there, so a reference key.
    obtain ⟨v, found⟩ : ∃ v, x.validators.data[i.toNat]? = some v :=
      ⟨_, Array.getElem?_eq_getElem (insideX i inNow)⟩
    obtain ⟨same, sameFound, key⟩ := validators_getElem?_of_validatorKeys_prefix kept found
    rw [laterFound] at sameFound
    cases sameFound
    have weightX : effectiveWeight x v.pubkey = v.effectiveBalance.toNat :=
      effectiveWeight_of_member uniqueX (by simpa using Array.mem_of_getElem? found)
    have reference : v.pubkey ∈ refKeys x := by
      unfold refKeys
      rw [justificationKeys_of_held pq nowOk]
      refine Finset.mem_filter.mpr ⟨?_, fun slashedX => slashed ?_⟩
      · simp only [keysAt, List.mem_toFinset, List.mem_filterMap]
        exact ⟨i, inNow, by simp [found]⟩
      · obtain ⟨w, read, flag⟩ := persists _ v found (slashed_of_slashedAt uniqueX found slashedX)
        rw [laterFound] at read
        cases read
        exact ⟨later, by simpa using Array.mem_of_getElem? laterFound, rfl, flag⟩
    simp [key, reference, weightX, inNow, effectiveBalanceNat_of_found found]
  · simp [inNow]

/-- **The boundary stake at PQ, by index.**

The previous-epoch voters of `y` outside its current voters are in its previous core only. -/
theorem boundaryStake_le_core (pq : .pq ≤ fork) {y : BeaconState preset fork}
    (uniqueY : PubkeysDistinct y) {current previous : AttestingSet preset}
    (currentOk : getAttestingSet y pq (getCurrentEpoch y) = .ok current)
    (previousOk : getAttestingSet y pq (getPreviousEpoch y) = .ok previous)
    (insideY : ∀ i ∈ previous.core.data.toList, i.toNat < y.validators.data.size) :
    boundaryStake ⟨fork, y⟩ ≤
      stake (effectiveBalanceNat y)
        (previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList)) := by
  classical
  let left := previous.core.data.toList.filter (· ∉ current.core.data.toList)
  have leftInside : ∀ i ∈ left, i.toNat < y.validators.data.size :=
    fun i member => insideY i (List.mem_filter.mp member).1
  have covered : recentRefKeys y \ refKeys y ⊆ keysAt y left := by
    intro k member
    obtain ⟨recent, notCurrent⟩ := Finset.mem_sdiff.mp member
    unfold recentRefKeys at recent
    unfold refKeys at notCurrent
    have voters : justificationVoters y (getPreviousEpoch y) = previous.core.data.toList := by
      simp [justificationVoters, pq, previousOk]
    rw [justificationKeys_of_held pq currentOk, voters] at recent
    rw [justificationKeys_of_held pq currentOk] at notCurrent
    obtain ⟨either, unslashed⟩ := Finset.mem_filter.mp recent
    rcases Finset.mem_union.mp either with inCurrent | inPrevious
    · exact absurd (Finset.mem_filter.mpr ⟨inCurrent, unslashed⟩) notCurrent
    · simp only [keysAt, List.mem_toFinset, List.mem_filterMap] at inPrevious ⊢
      obtain ⟨i, inside, read⟩ := inPrevious
      refine ⟨i, List.mem_filter.mpr ⟨inside, decide_eq_true fun core => notCurrent ?_⟩, read⟩
      refine Finset.mem_filter.mpr ⟨?_, unslashed⟩
      simp only [keysAt, List.mem_toFinset, List.mem_filterMap]
      exact ⟨i, core, read⟩
  have weight := keys_weight y left uniqueY leftInside
  unfold boundaryStake
  refine (Models.stake_mono covered).trans (weight.trans_le ?_)
  have same : left.toFinset =
      previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList) := by
    ext i
    simp [left]
  unfold stake
  rw [← same]
  refine Finset.sum_le_sum fun i member => ?_
  obtain ⟨v, found⟩ : ∃ v, y.validators.data[i.toNat]? = some v :=
    ⟨_, Array.getElem?_eq_getElem (leftInside i (List.mem_toFinset.mp member))⟩
  simp [found, effectiveBalanceNat_of_found found]

end EthLib.Consensus.DirectSafety

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- **The gain side of a window from PQ (r1015 §4c, step 2).**

Take a state that a run from the source reaches by `high + 1`.

Take the core that the state reads for its next epoch.

`B` holds the source's core of `c + 1`, so the members outside `B` entered at the updates.

Each entrant has a weight `ω`, its effective balance at the update that admitted it.

Their weights and the budget kept fit the source's budget, the churns and the departed shares.

An entrant in a core of a later state by `high + 1` weighs there at most its weight plus its cap.
-/
theorem Run.coreEntered_carry_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source : BeaconState preset fork} {last : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, source⟩ last) {high churn : ℕ} {departed : ℕ → ℕ}
    {riseOf : ValidatorIndex → ℕ}
    (churns : RunCoreChurnUpTo config checks source high churn)
    (departs : RunCoreDepartedUpTo config checks source high departed)
    (rises : RunKeyRiseUpTo config checks source high riseOf)
    {B : Finset ValidatorIndex}
    (base : ∀ set, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok set →
      ∀ v ∈ set.core.data.toList, v ∈ B)
    (within : (getCurrentEpoch last.state).toNat ≤ high + 1) :
    ∃ state : BeaconState preset fork, last = ⟨fork, state⟩ ∧
      ∃ ω : ValidatorIndex → ℕ,
        (∀ set, getAttestingSet state pq (getCurrentEpoch state + 1) = .ok set →
          ∑ v ∈ set.core.data.toList.toFinset.filter (· ∉ B), ω v +
              (state.coreEntryBalance pq).toNat ≤
            (source.coreEntryBalance pq).toNat +
              ((getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat) * churn +
              ∑ i ∈ Finset.range
                  ((getCurrentEpoch state).toNat - (getCurrentEpoch source).toNat),
                departed ((getCurrentEpoch source).toNat + i)) ∧
        (∀ later : BeaconState preset fork,
          Nonempty (Run config checks ⟨fork, state⟩ ⟨fork, later⟩) →
          (getCurrentEpoch later).toNat ≤ high + 1 →
          ∀ set, getAttestingSet state pq (getCurrentEpoch state + 1) = .ok set →
            ∀ v ∈ set.core.data.toList, v ∉ B → CoreKeyAt later v →
              effectiveBalanceNat later v ≤ ω v + riseOf v) := by
  induction run with
  | nil =>
    refine ⟨source, rfl, fun _ => 0, fun set ok => ?_,
      fun later _ _ set ok v member out _ => absurd (base set ok v member) out⟩
    have empty : set.core.data.toList.toFinset.filter (· ∉ B) = ∅ :=
      Finset.filter_false_of_mem fun v member out =>
        out (base set ok v (List.mem_toFinset.mp member))
    simp [empty]
  | @snoc middle last pre step ih =>
    have up := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    obtain ⟨m, rfl, ω, bound, risen⟩ := ih (by omega)
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    dsimp only at low
    obtain ⟨n, rfl, kept | crossed⟩ := Step.coreUpdate_cases pq step
    · -- The step keeps the epoch, the sets and the budget.
      obtain ⟨epochEq, sets, budget⟩ := kept
      refine ⟨n, rfl, ω, fun set ok => ?_, fun later ⟨rest⟩ bounded set ok => ?_⟩
      · rw [epochEq, sets] at ok
        rw [epochEq, budget]
        exact bound set ok
      · rw [epochEq, sets] at ok
        exact risen later ⟨(Run.nil.snoc step).append rest⟩ bounded set ok
    · -- The step runs the update of `m`'s epoch.
      obtain ⟨slotRun, update, next, epochOk, head, updated, updateEpoch, headSets, headBudget,
        tailSets, tailBudget, nEpoch, rfl⟩ := crossed
      dsimp only at within
      have input : UpdateInputUpTo config checks source update high :=
        ⟨m, slotRun, next, ⟨pre⟩, by omega, epochOk, head, updated⟩
      obtain ⟨after, previous, written, actionOk, previousOk, writtenOk, entered⟩ :=
        input.entered_carry_le lookahead pq churns departs
      obtain rfl : after = next := Except.ok.inj (actionOk.symm.trans updated)
      rw [updateEpoch, headSets] at previousOk
      rw [updateEpoch] at writtenOk entered
      rw [headBudget] at entered
      have fits := (getCurrentEpoch slotRun.result).toNat_lt
      have resultEq : getCurrentEpoch slotRun.result = getCurrentEpoch m + 1 :=
        UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
          exact nEpoch)
      have nNext : getCurrentEpoch slotRun.result + 1 = getCurrentEpoch m + 2 := by
        rw [resultEq]
        exact UInt64.add_assoc _ _ _
      -- An entrant weighs what the update admitted it at, and a kept member keeps its weight.
      let ω' : ValidatorIndex → ℕ := fun v =>
        if v ∈ previous.core.data.toList then ω v else effectiveBalanceNat update v
      refine ⟨slotRun.result, rfl, ω', fun set ok => ?_, fun later ⟨rest⟩ bounded set ok => ?_⟩
      · rw [tailSets, nNext, writtenOk] at ok
        obtain rfl := Except.ok.inj ok
        have before := bound previous previousOk
        set W := written.core.data.toList.toFinset.filter (· ∉ B) with hW
        have split := Finset.sum_filter_add_sum_filter_not W (· ∈ previous.core.data.toList) ω'
        have kept : ∑ v ∈ W.filter (· ∈ previous.core.data.toList), ω' v ≤
            ∑ v ∈ previous.core.data.toList.toFinset.filter (· ∉ B), ω v := by
          rw [Finset.sum_congr rfl fun v member => ite_eq_left (Finset.mem_filter.mp member).2]
          refine Finset.sum_le_sum_of_subset fun v member => ?_
          simp only [W, Finset.mem_filter, List.mem_toFinset] at member ⊢
          exact ⟨member.2, member.1.2⟩
        have fresh : ∑ v ∈ W.filter (· ∉ previous.core.data.toList), ω' v ≤
            stake (effectiveBalanceNat update)
              (written.core.data.toList.toFinset.filter (· ∉ previous.core.data.toList)) := by
          rw [Finset.sum_congr rfl fun v member => ite_eq_right (Finset.mem_filter.mp member).2]
          refine Finset.sum_le_sum_of_subset fun v member => ?_
          simp only [W, Finset.mem_filter, List.mem_toFinset] at member ⊢
          exact ⟨member.1.1, member.2⟩
        have count : (getCurrentEpoch m).toNat + 1 - (getCurrentEpoch source).toNat =
            (getCurrentEpoch m).toNat - (getCurrentEpoch source).toNat + 1 := by omega
        have lastEpoch : (getCurrentEpoch source).toNat +
            ((getCurrentEpoch m).toNat - (getCurrentEpoch source).toNat) =
            (getCurrentEpoch m).toNat := by omega
        rw [tailBudget, nEpoch, count, Finset.sum_range_succ, lastEpoch, Nat.succ_mul]
        unfold stake at entered fresh
        omega
      · rw [tailSets, nNext, writtenOk] at ok
        obtain rfl := Except.ok.inj ok
        intro v member out cored
        by_cases inPrevious : v ∈ previous.core.data.toList
        · simp only [ω', inPrevious, ↓reduceIte]
          exact risen later ⟨(Run.nil.snoc step).append rest⟩ bounded previous previousOk v
            inPrevious out cored
        · simp only [ω', inPrevious, ↓reduceIte]
          have cap := rises.2 update later
            ⟨m, slotRun, after, ⟨pre⟩, by omega, epochOk, head, updated, ⟨rest⟩, bounded⟩ v cored
          omega

/-- An assumption on the runs from a source: each update by `high` opens with at most `opening`.

It bounds the `core_entry_balance` at each update input up to `high`. -/
def RunCoreOpeningUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high opening : ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    ∀ pq : .pq ≤ fork, (update.coreEntryBalance pq).toNat ≤ opening

/-- **The boundary of a window state from PQ (r1015 §4c, step 2).**

Take a state `y` that a run from the source reaches at an epoch `t` from `c + 2` to `high + 1`.

The seed lookahead is one epoch, and the ring holds three sets.

The members of `y`'s previous core outside its current core left at the update at `t - 2`.

At `y`'s weights they weigh at most the update's opening, churn and twice its departed share.

Each also pays its rise cap. -/
theorem Run.boundary_le {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source y : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, y⟩) {high opening churn : ℕ}
    {departed : ℕ → ℕ} {riseOf : ValidatorIndex → ℕ}
    (openings : RunCoreOpeningUpTo config checks source high opening)
    (churns : RunCoreChurnUpTo config checks source high churn)
    (departs : RunCoreDepartedUpTo config checks source high departed)
    (rises : RunKeyRiseUpTo config checks source high riseOf)
    (late : (getCurrentEpoch source).toNat + 2 ≤ (getCurrentEpoch y).toNat)
    (within : (getCurrentEpoch y).toNat ≤ high + 1) {current previous : AttestingSet preset}
    (currentOk : getAttestingSet y pq (getCurrentEpoch y) = .ok current)
    (previousOk : getAttestingSet y pq (getPreviousEpoch y) = .ok previous) :
    stake (effectiveBalanceNat y)
        (previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList)) ≤
      opening + churn + 2 * departed ((getCurrentEpoch y).toNat - 2) +
        ∑ v ∈ previous.core.data.toList.toFinset.filter (· ∉ current.core.data.toList),
          riseOf v := by
  obtain ⟨mid, slotRun, update, next, ⟨reach⟩, midEpoch, epochOk, head, updated, updateEpoch,
    headSets, tailSets, resultEpoch, -, ⟨rest⟩⟩ :=
    Run.update_of_epoch_lt pq run (E := (getCurrentEpoch y).toNat - 2) (by omega)
      (by dsimp only; omega)
  have input : UpdateInputUpTo config checks source update high :=
    ⟨mid, slotRun, next, ⟨reach⟩, by omega, epochOk, head, updated⟩
  obtain ⟨after, read, written, actionOk, readOk, writtenOk, fits, removed⟩ :=
    input.removed_carry_update_le lookahead pq churns departs
  obtain rfl : after = next := Except.ok.inj (actionOk.symm.trans updated)
  have updateNat : (getCurrentEpoch update).toNat = (getCurrentEpoch y).toNat - 2 := by
    rw [updateEpoch, midEpoch]
  -- `y` reads the written set as its current one.
  have currentEq : getCurrentEpoch y = getCurrentEpoch update + 2 :=
    UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega)
  have keptCurrent := Run.getAttestingSet_kept lookahead three rest pq pq
    (hi := (getCurrentEpoch y).toNat) (e := getCurrentEpoch y)
    (fun _ low _ => by dsimp only at low; omega) le_rfl
  dsimp only at keptCurrent
  rw [keptCurrent, tailSets, currentEq, writtenOk] at currentOk
  obtain rfl := Except.ok.inj currentOk
  -- `y` reads the set that the update read as its previous one.
  have previousNat := getPreviousEpoch_toNat y
  have previousEq : getPreviousEpoch y = getCurrentEpoch update + 1 :=
    UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega)
  have keptPrevious := Run.getAttestingSet_kept lookahead three rest pq pq
    (hi := (getCurrentEpoch y).toNat) (e := getPreviousEpoch y)
    (fun _ low _ => by dsimp only at low; omega) le_rfl
  dsimp only at keptPrevious
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have unwritten := getAttestingSet_processAttestingSetUpdate_of_ne lookahead three edge
    (e := getPreviousEpoch y) (by omega)
  rw [keptPrevious, tailSets, unwritten, previousEq, readOk] at previousOk
  obtain rfl := Except.ok.inj previousOk
  have spent := removed read.core.data.toList.toFinset fun v member => List.mem_toFinset.mp member
  have opened := openings update input pq
  have risen := rises.stake_le_update (later := y)
    ⟨mid, slotRun, after, ⟨reach⟩, by omega, epochOk, head, updated, ⟨rest⟩, within⟩
    (S := read.core.data.toList.toFinset.filter (· ∉ written.core.data.toList))
    fun v member => by
      simp only [CoreKeyAt, pq, ↓reduceDIte]
      refine .inr ⟨read, ?_, List.mem_toFinset.mp (Finset.mem_filter.mp member).1⟩
      rw [keptPrevious, tailSets, unwritten, previousEq, readOk]
  rw [updateNat] at spent
  omega

end EthLib.Consensus.Models.Network
