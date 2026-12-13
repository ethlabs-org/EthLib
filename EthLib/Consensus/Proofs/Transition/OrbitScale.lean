module

public import EthLib.Consensus.Transition.EpochRewards
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Nat.Sqrt
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.Uint64
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When the orbit scaling of a flag's deltas is total

From PQ, `scaleOrbitDeltas` scales each orbit validator's reward and penalty by `C / K`.

Here `C = orbitCandidateCount`, `K` is the size of the orbit, and the division rounds down.

It uses checked `uint64` arithmetic (PQ `process_rewards_and_penalties` at spec e181c0d1e).

Forms: #13/7557060474, ruled at r574 (#13/7557136901).

Ported from the ring model (accepted by a5f9 at aa6657bd7) at r648.

- `scaleOrbitDeltas_ok`: the pass reads the previous epoch's set itself.
  Assume that read, an orbit without duplicates, and every orbit index inside both arrays.
  If also `d * C < 2^64` for each orbit delta `d`, the pass succeeds.
  Each orbit entry becomes `d * C / K`, and every other entry stays.
  `scaleOrbitDeltas_ok_iff` gives the converse: the pass succeeds only under those conditions.
- `fit_of_lt`: `C < 2^26` and `d < 2^38` give `d * C < 2^64`.
- `length_le_of_nodup`: take distinct indices inside the registry.
  Then `C` is at most the registry size.
- `penalty_lt_mainnet`: a flag penalty is below `2^33` on mainnet, with no stake-ratio hypothesis.
  It still takes the cap, the floor and the weight.
- `PrevSetStakeWithin` is the named scenario assumption of r574 gap B (ratio 5, r589).
  Under it the bridge `participating_le_of_within` and `increments_le` give `P ≤ 5 · N + 4`.
  Under it `reward_lt_mainnet` puts a flag reward below `2^36`.

The delta bounds are stated on the spec's formulas.

For a penalty that is `⌊b · w / 64⌋`, and for a reward `⌊b · w · P / (N · 64)⌋`.

Here `b = ⌊eb / INC⌋ · ⌊INC · BASE_REWARD_FACTOR / isqrt total⌋`.

The formulas are those of `addFlagDelta` and `getBaseReward`.

From PQ `total` is `getTotalActiveStake`, every active validator's effective balance.

The bounds read only `total ≥ INC`, which `getTotalBalance`'s floor gives.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The entry an orbit validator's delta becomes: `d * C / K`, in `uint64` arithmetic. -/
def AttestingSet.scaled (set : AttestingSet preset) (delta : Gwei) : Gwei :=
  delta * set.orbitCandidateCount / set.orbit.data.size.toUInt64

/-- A delta array after the scaling: the entry at each orbit index is scaled once. -/
def AttestingSet.scaledAt (set : AttestingSet preset) (deltas : Array Gwei) : Array Gwei :=
  deltas.mapIdx fun j d =>
    if j ∈ set.orbit.data.toList.map (·.toNat) then set.scaled d else d

/-- A fold that rewrites one entry of each of two arrays per index, given each step's result.

Each index of `l` is visited once, so the result is the start with those entries rewritten.

A step needs its two entries to satisfy `fit`; the entries it reads are those of the start. -/
private theorem foldlM_rewrite {ε : Type}
    (g : Array Gwei × Array Gwei → ValidatorIndex → Except ε (Array Gwei × Array Gwei))
    (f : Gwei → Gwei) (fit : Gwei → Prop)
    (step : ∀ (r p : Array Gwei) (i : ValidatorIndex), i.toNat < r.size →
      i.toNat < p.size → fit r[i.toNat]! → fit p[i.toNat]! →
        g (r, p) i = .ok (r.setIfInBounds i.toNat (f r[i.toNat]!),
          p.setIfInBounds i.toNat (f p[i.toNat]!))) :
    ∀ (l : List ValidatorIndex) (r p : Array Gwei), l.Nodup →
      (∀ i ∈ l, i.toNat < r.size ∧ i.toNat < p.size ∧ fit r[i.toNat]! ∧
        fit p[i.toNat]!) →
      l.foldlM g (r, p) = .ok (r.mapIdx fun j d => if j ∈ l.map (·.toNat) then f d else d,
        p.mapIdx fun j d => if j ∈ l.map (·.toNat) then f d else d)
  | [], r, p, _, _ => by
    simp only [List.foldlM, List.map_nil, List.not_mem_nil, ↓reduceIte]
    congr 1
    congr 1 <;> apply Array.ext (by simp) <;> intro j _ _ <;> simp
  | i :: rest, r, p, nodup, inside => by
    obtain ⟨notRest, restNodup⟩ := List.nodup_cons.mp nodup
    obtain ⟨inR, inP, fitR, fitP⟩ := inside i List.mem_cons_self
    -- `rest` holds no index equal to `i`, so it reads the start's entries.
    have other : i.toNat ∉ rest.map (·.toNat) := by
      simp only [List.mem_map, not_exists, not_and]
      intro i' member same
      exact notRest (UInt64.toNat_inj.mp same ▸ member)
    have apart : ∀ i' ∈ rest, i.toNat ≠ i'.toNat := fun i' member same =>
      other (List.mem_map.mpr ⟨i', member, same.symm⟩)
    simp only [List.foldlM_cons, step r p i inR inP fitR fitP, bind, Except.bind]
    rw [foldlM_rewrite g f fit step rest _ _ restNodup fun i' member => by
      obtain ⟨inR', inP', fitR', fitP'⟩ := inside i' (List.mem_cons_of_mem _ member)
      have ne := apart i' member
      simp only [Array.size_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds, ne,
        ↓reduceIte]
      exact ⟨inR', inP', by simpa [getElem!_def] using fitR', by simpa [getElem!_def] using fitP'⟩]
    congr 1
    congr 1 <;> apply Array.ext (by simp) <;> intro j inside₁ inside₂ <;>
      by_cases same : i.toNat = j
    all_goals first
      | (subst same
         simp [getElem!_def, Array.getElem?_eq_getElem inR, Array.getElem?_eq_getElem inP]
         intro x member equal
         exact absurd equal.symm (apart x member))
      | (simp only [Array.size_mapIdx, Array.size_setIfInBounds] at inside₁
         simp [same, Ne.symm same, inside₁])

/-- From the premises of #13/7557060474 form 1, the orbit scaling of a flag succeeds.

The orbit has no duplicates (L8, M5).

Each orbit index is inside both arrays.

Lane E's `orbit ⊆ registered` discharges that when the arrays have the size of the registry.

Each orbit delta times `C` fits 64 bits.

`K` fits 64 bits by the bound of the orbit's list.

Each orbit entry becomes `d * C / K`, and every other entry stays. -/
theorem scaleOrbitDeltas_ok (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (set : AttestingSet preset) (rewards penalties : Array Gwei)
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (nodup : set.orbit.data.toList.Nodup)
    (inside : ∀ i ∈ set.orbit.data, i.toNat < rewards.size ∧ i.toNat < penalties.size)
    (fits : ∀ i ∈ set.orbit.data,
      (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧
        (penalties[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64) :
    scaleOrbitDeltas state pq (rewards, penalties) =
      .ok (set.scaledAt rewards, set.scaledAt penalties) := by
  -- The pass reads the previous epoch's set itself.
  simp only [scaleOrbitDeltas, liftAccessor, read, Except.mapError, bind, Except.bind,
    ← Array.foldlM_toList]
  by_cases empty : set.orbit.data = #[]
  · simp only [AttestingSet.scaledAt, empty, Array.toList_empty, List.foldlM, List.map_nil,
      List.not_mem_nil, ↓reduceIte]
    congr 1
    congr 1 <;> apply Array.ext (by simp) <;> intro j _ _ <;> simp
  -- A nonempty orbit has `0 < K < 2^64`, so the division never fails.
  have nonzero : 0 < set.orbit.data.size := Array.size_pos_iff.mpr empty
  have below := Nat.lt_of_le_of_lt set.orbit.bound preset.ATTESTING_SET_LIMIT.toNat_lt
  have positive : set.orbit.data.size.toUInt64 ≠ 0 := by
    intro zero
    have := congrArg UInt64.toNat zero
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_zero] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  have converted : ofNatChecked set.orbit.data.size = .ok set.orbit.data.size.toUInt64 := by
    simp [ofNatChecked, ofNat?, show set.orbit.data.size < 18446744073709551616 by omega,
      UInt64.ofNatLT_eq_ofNat]
  unfold AttestingSet.scaledAt
  refine foldlM_rewrite _ set.scaled
    (fun d => d.toNat * set.orbitCandidateCount.toNat < 2 ^ 64) ?_ set.orbit.data.toList
    rewards penalties nodup fun i member => by
      have member : i ∈ set.orbit.data := Array.mem_toList_iff.mp member
      exact ⟨(inside i member).1, (inside i member).2, (fits i member).1, (fits i member).2⟩
  intro r p i inR inP fitR fitP
  simp only [getElem!_def, Array.getElem?_eq_getElem inR, Array.getElem?_eq_getElem inP]
    at fitR fitP ⊢
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at fitR fitP
  simp [liftArith, mulChecked, divChecked, converted, fitR, fitP, positive, inR,
    inP, AttestingSet.scaled, Array.setIfInBounds_def, pure, Except.pure, Except.mapError]

/-! ## The issuance of the orbit (r659) -/

/-- An orbit entry after the scaling, in whole numbers: `d * C / K`, when `d * C` fits. -/
theorem AttestingSet.toNat_scaled {set : AttestingSet preset} {delta : Gwei}
    (fit : delta.toNat * set.orbitCandidateCount.toNat < 2 ^ 64) :
    (set.scaled delta).toNat =
      delta.toNat * set.orbitCandidateCount.toNat / set.orbit.data.size := by
  -- The orbit is at most `ATTESTING_SET_LIMIT`, so its size fits 64 bits.
  have below := Nat.lt_of_le_of_lt set.orbit.bound preset.ATTESTING_SET_LIMIT.toNat_lt
  unfold AttestingSet.scaled
  rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt fit]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Ported from L6's `scaleOrbitDeltas_issuance_le` (ring model, d762ba938) to arrays.

With orbit rewards at most `r` and a fitting scaling, the scaled rewards total at most `C * r`.

Its `K` entries are each at most `r * C / K`. -/
theorem scaleOrbitDeltas_issuance_le {set : AttestingSet preset} {rewards : Array Gwei} {r : Nat}
    (inside : ∀ i ∈ set.orbit.data, i.toNat < rewards.size)
    (fits : ∀ i ∈ set.orbit.data,
      (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64)
    (bounded : ∀ i ∈ set.orbit.data, (rewards[i.toNat]!).toNat ≤ r) :
    (set.orbit.data.toList.map fun i => ((set.scaledAt rewards)[i.toNat]!).toNat).sum ≤
      set.orbitCandidateCount.toNat * r := by
  -- Each entry is at most `r * C / K`.
  have each : ∀ i ∈ set.orbit.data.toList, ((set.scaledAt rewards)[i.toNat]!).toNat ≤
      r * set.orbitCandidateCount.toNat / set.orbit.data.size := by
    intro i member
    have member : i ∈ set.orbit.data := Array.mem_toList_iff.mp member
    have lt := inside i member
    have entry : (set.scaledAt rewards)[i.toNat]! = set.scaled rewards[i.toNat] := by
      simp only [AttestingSet.scaledAt, getElem!_def, Array.getElem?_mapIdx,
        Array.getElem?_eq_getElem lt, Option.map_some]
      rw [ite_eq_left (List.mem_map.mpr ⟨i, Array.mem_toList_iff.mpr member, rfl⟩)]
    have fit := fits i member
    have bound := bounded i member
    simp only [getElem!_def, Array.getElem?_eq_getElem lt] at fit bound
    rw [entry, AttestingSet.toNat_scaled fit]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ bound)
  -- So the `K` entries sum to at most `K * (r * C / K) ≤ r * C`.
  have summed := EthLib.Base.sum_map_le each
  rw [Array.length_toList] at summed
  calc _ ≤ set.orbit.data.size * (r * set.orbitCandidateCount.toNat / set.orbit.data.size) :=
        summed
    _ ≤ r * set.orbitCandidateCount.toNat := Nat.mul_div_le _ _
    _ = set.orbitCandidateCount.toNat * r := Nat.mul_comm _ _

/-- Assume `C ≤ scale * K` and a fitting scaling.

Then the scaled orbit rewards total at most `scale` times the raw orbit rewards.

Each entry `d * C / K` is at most `d * scale`. -/
theorem scaleOrbitDeltas_sum_le_scale {set : AttestingSet preset} {rewards : Array Gwei}
    {scale : Nat} (inside : ∀ i ∈ set.orbit.data, i.toNat < rewards.size)
    (fits : ∀ i ∈ set.orbit.data,
      (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64)
    (scaled : set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size) :
    (set.orbit.data.toList.map fun i => ((set.scaledAt rewards)[i.toNat]!).toNat).sum ≤
      scale * (set.orbit.data.toList.map fun i => (rewards[i.toNat]!).toNat).sum := by
  rw [← EthLib.Base.sum_map_mul_left]
  refine EthLib.Base.sum_map_le_sum_map fun i member => ?_
  have member : i ∈ set.orbit.data := Array.mem_toList_iff.mp member
  have lt := inside i member
  have positive : 0 < set.orbit.data.size := Array.size_pos_of_mem member
  have entry : (set.scaledAt rewards)[i.toNat]! = set.scaled rewards[i.toNat] := by
    simp only [AttestingSet.scaledAt, getElem!_def, Array.getElem?_mapIdx,
      Array.getElem?_eq_getElem lt, Option.map_some]
    rw [ite_eq_left (List.mem_map.mpr ⟨i, Array.mem_toList_iff.mpr member, rfl⟩)]
  have fit := fits i member
  simp only [getElem!_def, Array.getElem?_eq_getElem lt] at fit
  rw [entry, AttestingSet.toNat_scaled fit]
  simp only [getElem!_def, Array.getElem?_eq_getElem lt]
  -- `d * C / K ≤ d * (scale * K) / K = d * scale`.
  calc (rewards[i.toNat]).toNat * set.orbitCandidateCount.toNat / set.orbit.data.size
      ≤ (rewards[i.toNat]).toNat * (scale * set.orbit.data.size) / set.orbit.data.size :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ scaled)
    _ = scale * (rewards[i.toNat]).toNat := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel _ positive, Nat.mul_comm]

/-- A checked scaling `d * C / K` that succeeds fits and equals the scaled entry. -/
private theorem scaled_of_checked {set : AttestingSet preset} {d prod k q : UInt64}
    (product : mulChecked d set.orbitCandidateCount = .ok prod)
    (converted : ofNatChecked set.orbit.data.size = .ok k) (quotient : divChecked prod k = .ok q) :
    d.toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧ q = set.scaled d := by
  obtain ⟨fit, prodValue⟩ := mulChecked_ok_iff.mp product
  obtain ⟨small, kValue⟩ := ofNatChecked_ok_iff.mp converted
  obtain ⟨-, qValue⟩ := divChecked_ok_iff.mp quotient
  refine ⟨fit, UInt64.toNat_inj.mp ?_⟩
  rw [qValue, prodValue, kValue, AttestingSet.scaled, UInt64.toNat_div, UInt64.toNat_mul,
    Nat.mod_eq_of_lt fit]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt small]

/-- Conversely, a fold that succeeds visits indices inside both arrays whose entries fit.

Its result is the start with those entries rewritten, when each step succeeds only so. -/
private theorem foldlM_rewrite_inv {ε : Type}
    (g : Array Gwei × Array Gwei → ValidatorIndex → Except ε (Array Gwei × Array Gwei))
    (f : Gwei → Gwei) (fit : Gwei → Prop)
    (step : ∀ (r p r₁ p₁ : Array Gwei) (i : ValidatorIndex), g (r, p) i = .ok (r₁, p₁) →
      i.toNat < r.size ∧ i.toNat < p.size ∧ fit r[i.toNat]! ∧ fit p[i.toNat]! ∧
        r₁ = r.setIfInBounds i.toNat (f r[i.toNat]!) ∧
        p₁ = p.setIfInBounds i.toNat (f p[i.toNat]!)) :
    ∀ (l : List ValidatorIndex) (r p : Array Gwei) (out : Array Gwei × Array Gwei), l.Nodup →
      l.foldlM g (r, p) = .ok out →
      (∀ i ∈ l, i.toNat < r.size ∧ i.toNat < p.size ∧ fit r[i.toNat]! ∧ fit p[i.toNat]!) ∧
        out = (r.mapIdx fun j d => if j ∈ l.map (·.toNat) then f d else d,
          p.mapIdx fun j d => if j ∈ l.map (·.toNat) then f d else d)
  | [], r, p, out, _, ok => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    refine ⟨by simp, ?_⟩
    simp only [List.map_nil, List.not_mem_nil, ↓reduceIte]
    congr 1 <;> apply Array.ext (by simp) <;> intro j _ _ <;> simp
  | i :: rest, r, p, out, nodup, ok => by
    obtain ⟨notRest, restNodup⟩ := List.nodup_cons.mp nodup
    simp only [List.foldlM_cons, bind, Except.bind] at ok
    split at ok
    · cases ok
    rename_i next stepOk
    obtain ⟨r₁, p₁⟩ := next
    obtain ⟨inR, inP, fitR, fitP, rfl, rfl⟩ := step r p r₁ p₁ i stepOk
    obtain ⟨later, rfl⟩ := foldlM_rewrite_inv g f fit step rest _ _ out restNodup ok
    have other : i.toNat ∉ rest.map (·.toNat) := by
      simp only [List.mem_map, not_exists, not_and]
      intro i' member same
      exact notRest (UInt64.toNat_inj.mp same ▸ member)
    have apart : ∀ i' ∈ rest, i.toNat ≠ i'.toNat := fun i' member same =>
      other (List.mem_map.mpr ⟨i', member, same.symm⟩)
    refine ⟨fun i' member => ?_, ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨inR, inP, fitR, fitP⟩
      · have ne := apart i' member
        obtain ⟨inR', inP', fitR', fitP'⟩ := later i' member
        simp only [Array.size_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds, ne,
          ↓reduceIte] at inR' inP' fitR' fitP'
        exact ⟨inR', inP', by simpa [getElem!_def] using fitR',
          by simpa [getElem!_def] using fitP'⟩
    congr 1 <;> apply Array.ext (by simp) <;> intro j inside₁ inside₂ <;>
      by_cases same : i.toNat = j
    all_goals first
      | (subst same
         simp [getElem!_def, Array.getElem?_eq_getElem inR, Array.getElem?_eq_getElem inP]
         intro x member equal
         exact absurd equal.symm (apart x member))
      | (simp only [Array.size_mapIdx, Array.size_setIfInBounds] at inside₁
         simp [same, Ne.symm same, inside₁])

/-- Conversely, a successful orbit scaling returns the scaled arrays (#13/7571512148).

Its checked products give `d * C < 2^64` for each orbit delta, so no fit premise is needed. -/
theorem scaleOrbitDeltas_eq_of_ok (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (set : AttestingSet preset) (rewards penalties : Array Gwei)
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (nodup : set.orbit.data.toList.Nodup) {out : Array Gwei × Array Gwei}
    (ok : scaleOrbitDeltas state pq (rewards, penalties) = .ok out) :
    out = (set.scaledAt rewards, set.scaledAt penalties) ∧
      ∀ i ∈ set.orbit.data, i.toNat < rewards.size ∧ i.toNat < penalties.size ∧
        (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧
        (penalties[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 := by
  have whole := ok
  simp only [scaleOrbitDeltas, liftAccessor, read, Except.mapError, bind, Except.bind,
    ← Array.foldlM_toList] at ok
  have facts := foldlM_rewrite_inv _ set.scaled
    (fun d => d.toNat * set.orbitCandidateCount.toNat < 2 ^ 64) ?step set.orbit.data.toList
    rewards penalties out nodup ok
  · obtain ⟨inside, rfl⟩ := facts
    refine ⟨rfl, fun i member => ?_⟩
    exact inside i (Array.mem_toList_iff.mpr member)
  case step =>
    intro r p r₁ p₁ i h
    simp only at h
    split at h
    · cases h
    rename_i v₁ heq₁
    split at h
    · cases h
    rename_i v₂ heq₂
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have entry : ∀ (values out : Array Gwei) (inside : i.toNat < values.size) (q : Gwei),
        liftArith (do
            divChecked (← mulChecked values[i.toNat] set.orbitCandidateCount)
              (← ofNatChecked set.orbit.data.size)) = .ok q →
        values.set i.toNat q inside = out →
        (values[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧
          out = values.setIfInBounds i.toNat (set.scaled values[i.toNat]!) := by
      intro values out inside q computed written
      simp only [liftArith, Except.mapError, bind, Except.bind] at computed
      split at computed
      · cases computed
      rename_i prod product
      split at product
      · cases product
      rename_i _ prodOk
      split at product
      · cases product
      rename_i k kOk
      obtain ⟨fit, rfl⟩ := scaled_of_checked prodOk kOk product
      simp only [Except.ok.injEq] at computed
      subst computed
      subst written
      simp only [getElem!_def, Array.getElem?_eq_getElem inside]
      exact ⟨fit, by rw [Array.setIfInBounds_def]; simp [inside]⟩
    split at heq₁
    rotate_left
    · cases heq₁
    rename_i insideR
    split at heq₁
    · cases heq₁
    rename_i q_r qOk_r
    split at qOk_r
    · cases qOk_r
    rename_i _ lifted_r
    simp only [Except.ok.injEq] at qOk_r
    subst qOk_r
    simp only [pure, Except.pure, Except.ok.injEq] at heq₁
    obtain ⟨fit_r, eq_r⟩ := entry r v₁ insideR _ lifted_r heq₁
    split at heq₂
    rotate_left
    · cases heq₂
    rename_i insideP
    split at heq₂
    · cases heq₂
    rename_i q_p qOk_p
    split at qOk_p
    · cases qOk_p
    rename_i _ lifted_p
    simp only [Except.ok.injEq] at qOk_p
    subst qOk_p
    simp only [pure, Except.pure, Except.ok.injEq] at heq₂
    obtain ⟨fit_p, eq_p⟩ := entry p v₂ insideP _ lifted_p heq₂
    exact ⟨insideR, insideP, fit_r, fit_p, eq_r, eq_p⟩

/-! ## The fit (#13 r574) -/


/-- Assume the read of the previous epoch's set and an orbit without repeats.

Then the scaling succeeds exactly when two conditions hold.

Each orbit index is inside both arrays, and each orbit delta times `C` fits 64 bits.

The result is then each array with its orbit entries scaled. -/
theorem scaleOrbitDeltas_ok_iff (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (set : AttestingSet preset) (rewards penalties : Array Gwei)
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (nodup : set.orbit.data.toList.Nodup) {out : Array Gwei × Array Gwei} :
    scaleOrbitDeltas state pq (rewards, penalties) = .ok out ↔
      out = (set.scaledAt rewards, set.scaledAt penalties) ∧
        ∀ i ∈ set.orbit.data, i.toNat < rewards.size ∧ i.toNat < penalties.size ∧
          (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧
          (penalties[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 := by
  refine ⟨scaleOrbitDeltas_eq_of_ok state pq set rewards penalties read nodup, ?_⟩
  rintro ⟨rfl, facts⟩
  exact scaleOrbitDeltas_ok state pq set rewards penalties read nodup
    (fun i member => ⟨(facts i member).1, (facts i member).2.1⟩)
    fun i member => ⟨(facts i member).2.2.1, (facts i member).2.2.2⟩
/-- `C < 2^26` and `d < 2^38` give `d * C < 2^64`, the fit of form 1 (r574). -/
theorem fit_of_lt {d c : Nat} (small : d < 2 ^ 38) (count : c < 2 ^ 26) : d * c < 2 ^ 64 :=
  calc d * c < 2 ^ 38 * 2 ^ 26 := Nat.mul_lt_mul_of_lt_of_lt small count
    _ = 2 ^ 64 := by decide

/-- A list of distinct indices, each inside a registry of `n` validators, has at most `n` entries.

Assume the registered indices are distinct (L8, M5).

Then the pool of an update, and so `C`, is at most the registry size. -/
theorem length_le_of_nodup {l : List ValidatorIndex} {n : Nat} (nodup : l.Nodup)
    (inside : ∀ i ∈ l, i.toNat < n) : l.length ≤ n := by
  have injective : (l.map (·.toNat)).Nodup :=
    List.Nodup.map (f := fun i : ValidatorIndex => i.toNat)
      (fun _ _ same => UInt64.toNat_inj.mp same) nodup
  have sub : l.map (·.toNat) ⊆ List.range n := fun j member => by
    obtain ⟨i, inL, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (inside i inL)
  simpa using (injective.subperm sub).length_le

/-! ## The largest orbit delta (#13 r574) -/

/-- On mainnet, a flag penalty `⌊b · w / 64⌋` is below `2^33`.

The base reward is `b = ⌊eb / INC⌋ · ⌊INC · BASE_REWARD_FACTOR / isqrt total⌋`.

Assume the effective balance is at most `MAX_EFFECTIVE_BALANCE_PQ` (8192 ETH).

Assume also a total of at least one increment.

Assume also a flag weight at most `TIMELY_TARGET_WEIGHT` (26).

Then the penalty is at most about `6.7 · 10^9`. -/
theorem penalty_lt_mainnet {eb total w : Nat} (cap : eb ≤ 8192 * 10 ^ 9)
    (floor : 10 ^ 9 ≤ total) (weight : w ≤ 26) :
    eb / 10 ^ 9 * (10 ^ 9 * 64 / total.sqrt) * w / 64 < 2 ^ 33 := by
  have root : 31622 ≤ total.sqrt := Nat.le_sqrt.mpr (by omega)
  have increments : eb / 10 ^ 9 ≤ 8192 := by omega
  have perIncrement : 10 ^ 9 * 64 / total.sqrt ≤ 10 ^ 9 * 64 / 31622 :=
    Nat.div_le_div_left root (by norm_num)
  have product : eb / 10 ^ 9 * (10 ^ 9 * 64 / total.sqrt) * w ≤
      8192 * (10 ^ 9 * 64 / 31622) * 26 :=
    Nat.mul_le_mul (Nat.mul_le_mul increments perIncrement) weight
  calc eb / 10 ^ 9 * (10 ^ 9 * 64 / total.sqrt) * w / 64
      ≤ 8192 * (10 ^ 9 * 64 / 31622) * 26 / 64 := Nat.div_le_div_right product
    _ < 2 ^ 33 := by norm_num

/-- Assume `P ≤ k · N + c` and `N ≥ 1`.

Then a flag reward `⌊b · w · P / (N · 64)⌋` is at most `(k + c) · b · w / 64`. -/
theorem reward_le_of_ratio {bw p n k c : Nat} (positive : 0 < n) (ratio : p ≤ k * n + c) :
    bw * p / (n * 64) ≤ (k + c) * bw / 64 := by
  have wide : p ≤ (k + c) * n := by
    have : c ≤ c * n := Nat.le_mul_of_pos_right c positive
    rw [Nat.add_mul]
    omega
  calc bw * p / (n * 64) ≤ (k + c) * bw * n / (64 * n) := by
        rw [Nat.mul_comm n 64]
        apply Nat.div_le_div_right
        calc bw * p ≤ bw * ((k + c) * n) := Nat.mul_le_mul_left _ wide
          _ = (k + c) * bw * n := by ring
    _ = (k + c) * bw / 64 := Nat.mul_div_mul_right _ _ positive

/-- `state.validators[index].effective_balance`, 0 outside the registry. -/
def effectiveBalanceOf (state : BeaconState preset fork) (index : ValidatorIndex) : Gwei :=
  (state.validators.data[index.toNat]?.map (·.effectiveBalance)).getD 0

/-- The stake of an attesting set.

It is the effective balances of its core and its orbit, summed over the lists as they stand.

Duplicates are included. -/
def AttestingSet.stake (state : BeaconState preset fork) (set : AttestingSet preset) : Nat :=
  ((set.core.data.toList ++ set.orbit.data.toList).map
    fun i => (effectiveBalanceOf state i).toNat).sum

/-- **Named ring scenario assumption (r574, ratio 5 at r589).**

The previous epoch's set holds at most five times the stake of the current epoch's.

It is a scenario assumption, not a law.

Honest departures from a thin set can break any fixed ratio.

For example (a5f9), a set of 160 ETH followed by one of 32 ETH defeats 2×.

About 1.0001 is an estimate for a large set, not a bound.

The estimate takes an orbit of about 0.2% of counted stake.

It takes departures of about 1.8k ETH per epoch against 33.7M.

R4's departure bound, with the orbit size, is to discharge it where it holds. -/
def PrevSetStakeWithin (state : BeaconState preset fork) (pq : .pq ≤ fork) : Prop :=
  ∀ previous current : AttestingSet preset,
    getAttestingSet state pq (getPreviousEpoch state) = .ok previous →
    getAttestingSet state pq (getCurrentEpoch state) = .ok current →
    previous.stake state ≤ 5 * current.stake state

/-- Distinct entries drawn from a list sum to at most the list's sum. -/
theorem sum_le_of_subset {l m : List ValidatorIndex} (f : ValidatorIndex → Nat) (nodup : l.Nodup)
    (sub : l ⊆ m) : (l.map f).sum ≤ (m.map f).sum := by
  obtain ⟨l', perm, sublist⟩ := nodup.subperm sub
  rw [← (perm.map f).sum_eq]
  exact (sublist.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The bridge (r589 change 1).**

Assume `PrevSetStakeWithin` and successful reads of the two sets.

Take a participating balance drawn without duplicates from the previous set.

Then it is at most five times the current set's balance, summed without duplicates.

The current set has no duplicates.

Lane E's M1/M2 give that for the core and core/orbit disjointness.

L8's M5 gives it for the orbit, which is a premise here until L8 proves it.

A duplicate index would let `stake` count a validator twice, so without it the link fails. -/
theorem participating_le_of_within {state : BeaconState preset fork} {pq : .pq ≤ fork}
    (within : PrevSetStakeWithin state pq) {previous current : AttestingSet preset}
    (previousOk : getAttestingSet state pq (getPreviousEpoch state) = .ok previous)
    (currentOk : getAttestingSet state pq (getCurrentEpoch state) = .ok current)
    {participants : List ValidatorIndex} (distinct : participants.Nodup)
    (drawn : participants ⊆ previous.core.data.toList ++ previous.orbit.data.toList)
    (unique : (current.core.data.toList ++ current.orbit.data.toList).Nodup) :
    (participants.map fun i => (effectiveBalanceOf state i).toNat).sum ≤
      5 * ((current.core.data.toList ++ current.orbit.data.toList).dedup.map
        fun i => (effectiveBalanceOf state i).toNat).sum := by
  rw [List.dedup_eq_self.mpr unique]
  exact (sum_le_of_subset _ distinct drawn).trans (within previous current previousOk currentOk)

/-- A core and an orbit, each without duplicates and disjoint, list no index twice.

This is the `unique` premise of `participating_le_of_within`.

L8's M5 gives the orbit half for the sets that the update and the upgrade write.

M5 is `processAttestingSetUpdate_orbit_nodup` and `computeUpgradeAttestingSet_orbit_nodup`.

aea8 accepted them at dbf563e1d.

Lane E's M1/M2 give the core and the disjointness. -/
theorem nodup_core_append_orbit {set : AttestingSet preset} (core : set.core.data.toList.Nodup)
    (orbit : set.orbit.data.toList.Nodup)
    (apart : ∀ i ∈ set.core.data.toList, i ∉ set.orbit.data.toList) :
    (set.core.data.toList ++ set.orbit.data.toList).Nodup :=
  List.nodup_append.mpr ⟨core, orbit, fun i inCore _ inOrbit same =>
    apart i inCore (same ▸ inOrbit)⟩

/-- Take a balance at most five times another, floored at one increment.

In whole increments it gives `P ≤ 5 · N + 4`. -/
theorem increments_le {participating total increment : Nat} (positive : 0 < increment)
    (ratio : participating ≤ 5 * total) :
    participating / increment ≤ 5 * (max increment total / increment) + 4 := by
  have floor : participating / increment ≤ 5 * max increment total / increment :=
    Nat.div_le_div_right (Nat.le_trans ratio (Nat.mul_le_mul_left 5 (Nat.le_max_right _ _)))
  have split : 5 * max increment total / increment ≤
      5 * (max increment total / increment) + 4 := by
    rw [Nat.div_le_iff_le_mul_add_pred positive]
    have eq := (Nat.div_add_mod (max increment total) increment).symm
    have lt := Nat.mod_lt (max increment total) positive
    generalize max increment total / increment = q at eq ⊢
    generalize max increment total % increment = r at eq lt
    rw [eq, show increment * (5 * q + 4) = 5 * (increment * q) + 4 * increment by ring]
    generalize increment * q = t
    omega
  exact floor.trans split

/-- Assume `PrevSetStakeWithin`, which gives `P ≤ 5 · N + 4` in increments through the bridge.

Then on mainnet a flag reward is below `2^36`, within the `2^38` that `C < 2^26` leaves.

A penalty is below `2^33` with no stake-ratio hypothesis (`penalty_lt_mainnet`).

That bound still takes the cap, the floor and the weight. -/
theorem reward_lt_mainnet {eb total w p n : Nat} (cap : eb ≤ 8192 * 10 ^ 9)
    (floor : 10 ^ 9 ≤ total) (weight : w ≤ 26) (positive : 0 < n) (ratio : p ≤ 5 * n + 4) :
    eb / 10 ^ 9 * (10 ^ 9 * 64 / total.sqrt) * w * p / (n * 64) < 2 ^ 36 := by
  have root : 31622 ≤ total.sqrt := Nat.le_sqrt.mpr (by omega)
  have increments : eb / 10 ^ 9 ≤ 8192 := by omega
  have perIncrement : 10 ^ 9 * 64 / total.sqrt ≤ 10 ^ 9 * 64 / 31622 :=
    Nat.div_le_div_left root (by norm_num)
  have product : eb / 10 ^ 9 * (10 ^ 9 * 64 / total.sqrt) * w ≤
      8192 * (10 ^ 9 * 64 / 31622) * 26 :=
    Nat.mul_le_mul (Nat.mul_le_mul increments perIncrement) weight
  calc eb / 10 ^ 9 * (10 ^ 9 * 64 / total.sqrt) * w * p / (n * 64)
      ≤ (5 + 4) * (eb / 10 ^ 9 * (10 ^ 9 * 64 / total.sqrt) * w) / 64 :=
        reward_le_of_ratio positive ratio
    _ ≤ (5 + 4) * (8192 * (10 ^ 9 * 64 / 31622) * 26) / 64 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ product)
    _ < 2 ^ 36 := by norm_num

end EthLib.Consensus
