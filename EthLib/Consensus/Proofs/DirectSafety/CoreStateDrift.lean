module

public import EthLib.Consensus.Proofs.DirectSafety.CoreDrift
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
