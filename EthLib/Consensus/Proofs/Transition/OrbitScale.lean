module

public import EthLib.Consensus.Transition.EpochRewards
public import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When the orbit scaling of a flag's deltas is total

From PQ, `scaleOrbitDeltas` multiplies each orbit validator's reward and penalty by
`C = orbitCandidateCount` and floor-divides by `K = len(orbit)`, with checked `uint64` arithmetic
(PQ `process_rewards_and_penalties` at spec e181c0d1e). Forms: #13/7557060474, ruled at r574
(#13/7557136901); ported from the ring model (accepted by a5f9 at aa6657bd7) at r648.

- `scaleOrbitDeltas_ok`: the pass reads the previous epoch's set itself. With that read, an orbit
  without duplicates, every orbit index inside both arrays, `K ≤ C`, and `d * C < 2^64` for each
  orbit delta `d`, the pass succeeds. Each orbit entry becomes `d * C / K`, and every other entry
  stays.
- `fit_of_lt`: `C < 2^26` and `d < 2^38` give `d * C < 2^64`.
- `length_le_of_nodup`: with distinct indices inside the registry, `C` is at most the registry
  size.
- `penalty_lt_mainnet`: a flag penalty is below `2^33` on mainnet, with no hypothesis.
- `PrevSetStakeWithin`, the named scenario assumption of r574 gap B (ratio 5, r589), the bridge
  `participating_le_of_within` and `increments_le` to `P ≤ 5 · N + 4`, and `reward_lt_mainnet`:
  under it a flag reward is below `2^36`.

The delta bounds are stated on the spec's formulas: `⌊b · w / 64⌋` for a penalty and
`⌊b · w · P / (N · 64)⌋` for a reward, with `b = ⌊eb / INC⌋ · ⌊INC · BASE_REWARD_FACTOR / isqrt
total⌋` (`addFlagDelta` and `getBaseReward`). From PQ `total` is `getTotalActiveStake`, every
active validator's effective balance; the bounds read only `total ≥ INC`, which
`getTotalBalance`'s floor gives.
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

Each index of `l` is visited once, so the result is the start with those entries rewritten. A
step needs its two entries to satisfy `fit`; the entries it reads are those of the start. -/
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

The orbit has no duplicates (L8, M5). Each orbit index is inside both arrays (lane E's
`orbit ⊆ registered`, with arrays the size of the registry). `K ≤ C` (lane E's
`orbit.length = min(ORBIT_SIZE, pool.length)` and `C = pool.length`). Each orbit delta times `C`
fits 64 bits.

Each orbit entry becomes `d * C / K`, and every other entry stays. -/
theorem scaleOrbitDeltas_ok (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (set : AttestingSet preset) (rewards penalties : Array Gwei)
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (nodup : set.orbit.data.toList.Nodup)
    (inside : ∀ i ∈ set.orbit.data, i.toNat < rewards.size ∧ i.toNat < penalties.size)
    (size : set.orbit.data.size ≤ set.orbitCandidateCount.toNat)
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
  -- A nonempty orbit has `0 < K ≤ C < 2^64`, so the division never fails.
  have nonzero : 0 < set.orbit.data.size := Array.size_pos_iff.mpr empty
  have below := set.orbitCandidateCount.toNat_lt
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

/-! ## The fit (#13 r574) -/

/-- `C < 2^26` and `d < 2^38` give `d * C < 2^64`, the fit of form 1 (r574). -/
theorem fit_of_lt {d c : Nat} (small : d < 2 ^ 38) (count : c < 2 ^ 26) : d * c < 2 ^ 64 :=
  calc d * c < 2 ^ 38 * 2 ^ 26 := Nat.mul_lt_mul_of_lt_of_lt small count
    _ = 2 ^ 64 := by decide

/-- A list of distinct indices, each inside a registry of `n` validators, has at most `n` entries.

With the registered indices distinct (L8, M5), the pool of an update, and so `C`, is at most the
registry size. -/
theorem length_le_of_nodup {l : List ValidatorIndex} {n : Nat} (nodup : l.Nodup)
    (inside : ∀ i ∈ l, i.toNat < n) : l.length ≤ n := by
  have injective : (l.map (·.toNat)).Nodup :=
    List.Nodup.map (f := fun i : ValidatorIndex => i.toNat)
      (fun _ _ same => UInt64.toNat_inj.mp same) nodup
  have sub : l.map (·.toNat) ⊆ List.range n := fun j member => by
    obtain ⟨i, inL, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (inside i inL)
  simpa using (injective.subperm sub).length_le
