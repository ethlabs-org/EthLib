import PqRing.Model
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# When the orbit scaling of a flag's deltas is total

`scaleOrbitDeltas` (sketch :282–300) multiplies each orbit validator's reward and penalty by
`C = orbitCandidateCount` and floor-divides by `K = len(orbit)`, with checked `uint64` arithmetic.
Forms: #13/7557060474, ruled at r574 (#13/7557136901).

- `scaleOrbitDeltas_ok`: the pass reads the previous epoch's set itself (spec fa80959a1). With
  that read, an orbit without duplicates, every orbit index inside both lists,
  `K ≤ C`, and `d * C < 2^64` for each orbit delta `d`, the pass succeeds. Each orbit entry
  becomes `d * C / K`, and every other entry stays.
- `fit_of_lt`: `C < 2^26` and `d < 2^38` give `d * C < 2^64`.
- `length_le_of_nodup` and `index_lt_of_isAttestingCandidate`: with distinct registered indices,
  `C` is at most the registry size. The registry grows only through `process_pending_deposits`,
  at most `MAX_PENDING_DEPOSITS_PER_EPOCH` per epoch (r574 gap A).
- `penalty_lt_mainnet`: a flag penalty is below `2^33` on mainnet, with no hypothesis.
- `PrevSetStakeWithin`, the named ring scenario assumption of r574 gap B (ratio 5, r589), the
  bridge `participating_le_of_within` and `increments_le` to `P ≤ 5 · N + 4`, and
  `reward_lt_mainnet`: under it a flag reward is below `2^36`.

The ring model has no flag-delta function yet, so the delta bounds are stated on the spec's
formulas: `⌊b · w / 64⌋` for a penalty and `⌊b · w · P / (N · 64)⌋` for a reward, with
`b = ⌊eb / INC⌋ · ⌊INC · BASE_REWARD_FACTOR / isqrt total⌋` (EthLib's `addFlagDelta` and
`getBaseReward`). From fa80959a1 `total` is `getTotalActiveStake`, every active validator's
effective balance; the bounds read only `total ≥ INC`, which `getTotalBalance`'s floor gives.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

/-- The entry an orbit validator's delta becomes: `d * C / K`, in `uint64` arithmetic. -/
def AttestingSet.scaled (set : AttestingSet) (delta : Gwei) : Gwei :=
  delta * set.orbitCandidateCount / set.orbit.length.toUInt64

/-- A delta list after the scaling: the entry at each orbit index is scaled once. -/
def scaledAt (set : AttestingSet) (deltas : List Gwei) : List Gwei :=
  deltas.mapIdx fun j d =>
    if j ∈ set.orbit.map (·.toNat) then set.scaled d else d

/-- A fold that rewrites one entry of each of two lists per index, given each step's result.

Each index of `l` is visited once, so the result is the start with those entries rewritten. A
step needs its two entries to satisfy `fit`; the entries it reads are those of the start. -/
private theorem foldlM_rewrite {ε : Type}
    (g : List Gwei × List Gwei → ValidatorIndex → Except ε (List Gwei × List Gwei))
    (f : Gwei → Gwei) (fit : Gwei → Prop)
    (step : ∀ (r p : List Gwei) (i : ValidatorIndex), i.toNat < r.length →
      i.toNat < p.length → fit r[i.toNat]! → fit p[i.toNat]! →
        g (r, p) i = .ok (r.set i.toNat (f r[i.toNat]!), p.set i.toNat (f p[i.toNat]!))) :
    ∀ (l : List ValidatorIndex) (r p : List Gwei), l.Nodup →
      (∀ i ∈ l, i.toNat < r.length ∧ i.toNat < p.length ∧ fit r[i.toNat]! ∧
        fit p[i.toNat]!) →
      l.foldlM g (r, p) = .ok (r.mapIdx fun j d => if j ∈ l.map (·.toNat) then f d else d,
        p.mapIdx fun j d => if j ∈ l.map (·.toNat) then f d else d)
  | [], r, p, _, _ => by
    simp only [List.foldlM, List.map_nil, List.not_mem_nil, ↓reduceIte]
    congr 1
    congr 1 <;> apply List.ext_getElem (by simp) <;> intro j _ _ <;> simp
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
      simp only [List.length_set, getElem!_def, List.getElem?_set, ne, ↓reduceIte]
      exact ⟨inR', inP', by simpa [getElem!_def] using fitR', by simpa [getElem!_def] using fitP'⟩]
    congr 1
    congr 1 <;> apply List.ext_getElem (by simp) <;> intro j inside₁ inside₂ <;>
      by_cases same : i.toNat = j
    all_goals first
      | (subst same
         simp [getElem!_def, List.getElem?_eq_getElem inR, List.getElem?_eq_getElem inP]
         intro x member equal
         exact absurd equal.symm (apart x member))
      | simp [same, Ne.symm same]

/-- From the premises of #13/7557060474 form 1, the orbit scaling of a flag succeeds.

The orbit has no duplicates (L8, M5). Each orbit index is inside both lists (lane E's
`orbit ⊆ registered`, with lists the size of the registry). `K ≤ C` (lane E's
`orbit.length = min(ORBIT_SIZE, pool.length)` and `C = pool.length`). Each orbit delta times `C`
fits 64 bits.

Each orbit entry becomes `d * C / K`, and every other entry stays. -/
theorem scaleOrbitDeltas_ok (s : RingState preset) (set : AttestingSet)
    (rewards penalties : List Gwei)
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (nodup : set.orbit.Nodup)
    (inside : ∀ i ∈ set.orbit, i.toNat < rewards.length ∧ i.toNat < penalties.length)
    (size : set.orbit.length ≤ set.orbitCandidateCount.toNat)
    (fits : ∀ i ∈ set.orbit,
      (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧
        (penalties[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64) :
    scaleOrbitDeltas s rewards penalties =
      .ok (scaledAt set rewards, scaledAt set penalties) := by
  -- The pass reads the previous epoch's set itself (D5, spec fa80959a1).
  simp only [scaleOrbitDeltas, read, bind, Except.bind]
  by_cases empty : set.orbit = []
  · simp only [scaledAt, empty, List.foldlM, List.map_nil, List.not_mem_nil,
      ↓reduceIte]
    congr 1
    congr 1 <;> apply List.ext_getElem (by simp) <;> intro j _ _ <;> simp
  -- A nonempty orbit has `0 < K ≤ C < 2^64`, so the division never fails.
  have positive : set.orbit.length.toUInt64 ≠ 0 := by
    have nonzero : 0 < set.orbit.length := List.length_pos_iff.mpr empty
    have below := set.orbitCandidateCount.toNat_lt
    intro zero
    have := congrArg UInt64.toNat zero
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_zero] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  unfold scaledAt
  refine foldlM_rewrite _ set.scaled
    (fun d => d.toNat * set.orbitCandidateCount.toNat < 2 ^ 64) ?_ set.orbit rewards penalties
    nodup fun i member => ⟨(inside i member).1, (inside i member).2, (fits i member).1,
      (fits i member).2⟩
  intro r p i inR inP fitR fitP
  simp only [getElem!_def, List.getElem?_eq_getElem inR, List.getElem?_eq_getElem inP]
    at fitR fitP ⊢
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at fitR fitP
  simp [arith, mulChecked, divChecked, fitR, fitP, positive, AttestingSet.scaled, pure,
    Except.pure, Except.mapError]

/-! ## The fit at run level (#13 r574) -/

/-- `C < 2^26` and `d < 2^38` give `d * C < 2^64`, the fit of form 1 (r574). -/
theorem fit_of_lt {d c : Nat} (small : d < 2 ^ 38) (count : c < 2 ^ 26) : d * c < 2 ^ 64 :=
  calc d * c < 2 ^ 38 * 2 ^ 26 := Nat.mul_lt_mul_of_lt_of_lt small count
    _ = 2 ^ 64 := by decide

/-- A list of distinct indices, each inside a registry of `n` validators, has at most `n` entries.

With the registered indices distinct (L8, M5), the pool of an update, and so `C`, is at most the
registry size: `isAttestingCandidate` holds only inside the registry
(`index_lt_of_isAttestingCandidate`). -/
theorem length_le_of_nodup {l : List ValidatorIndex} {n : Nat} (nodup : l.Nodup)
    (inside : ∀ i ∈ l, i.toNat < n) : l.length ≤ n := by
  have injective : (l.map (·.toNat)).Nodup :=
    nodup.map (fun _ _ same => UInt64.toNat_inj.mp same)
  have sub : l.map (·.toNat) ⊆ List.range n := fun j member => by
    obtain ⟨i, inL, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (inside i inL)
  simpa using (injective.subperm sub).length_le

/-- A candidate is a validator of the registry. -/
theorem index_lt_of_isAttestingCandidate {s : RingState preset} {index : ValidatorIndex}
    {epoch : Epoch} (candidate : isAttestingCandidate s index epoch = true) :
    index.toNat < s.beacon.validators.data.size := by
  unfold isAttestingCandidate at candidate
  cases read : s.beacon.validators.data[index.toNat]? with
  | none => simp [read] at candidate
  | some _ => exact (Array.getElem?_eq_some_iff.mp read).1

/-! ## The largest orbit delta (#13 r574) -/

/-- On mainnet, a flag penalty `⌊b · w / 64⌋` is below `2^33`.

The base reward is `b = ⌊eb / INC⌋ · ⌊INC · BASE_REWARD_FACTOR / isqrt total⌋`, with the effective
balance at most `MAX_EFFECTIVE_BALANCE_PQ` (8192 ETH), a total of at least one increment, and a
flag weight at most `TIMELY_TARGET_WEIGHT` (26). That is at most about `6.7 · 10^9`. -/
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

/-- A flag reward `⌊b · w · P / (N · 64)⌋` with `P ≤ k · N + c` and `N ≥ 1` is at most
`(k + c) · b · w / 64`. -/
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

/-- The stake of an attesting set: the effective balances of its core and its orbit, summed over
the lists as they stand, duplicates included. -/
def AttestingSet.stake (s : RingState preset) (set : AttestingSet) : Nat :=
  ((set.core ++ set.orbit).map fun i => (effectiveBalanceOf s i).toNat).sum

/-- **Named ring scenario assumption (r574, ratio 5 at r589).** The previous epoch's set holds at
most five times the stake of the current epoch's.

It is a scenario assumption, not a law: honest departures from a thin set can break any fixed
ratio (a5f9: a set of 160 ETH followed by one of 32 ETH defeats 2×). About 1.0001 is an estimate
for a large set (orbit about 0.2% of counted stake, departures about 1.8k ETH per epoch against
33.7M), not a bound. R4's departure bound, with the orbit size, is to discharge it where it
holds. -/
def PrevSetStakeWithin (s : RingState preset) : Prop :=
  ∀ previous current : AttestingSet,
    getAttestingSet s (getPreviousEpoch s.beacon) = .ok previous →
    getAttestingSet s (getCurrentEpoch s.beacon) = .ok current →
    previous.stake s ≤ 5 * current.stake s

/-- Distinct entries drawn from a list sum to at most the list's sum. -/
theorem sum_le_of_subset {l m : List ValidatorIndex} (f : ValidatorIndex → Nat) (nodup : l.Nodup)
    (sub : l ⊆ m) : (l.map f).sum ≤ (m.map f).sum := by
  obtain ⟨l', perm, sublist⟩ := nodup.subperm sub
  rw [← (perm.map f).sum_eq]
  exact (sublist.map f).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The bridge (r589 change 1).** Under `PrevSetStakeWithin` and successful reads of the two
sets, a participating balance drawn without duplicates from the previous set is at most five
times the current set's balance, summed without duplicates.

The current set has no duplicates: lane E's M1/M2 for the core and core/orbit disjointness, and
L8's M5 for the orbit, which is a premise here until L8 proves it. A duplicate index would let
`stake` count a validator twice, so without it the link fails. -/
theorem participating_le_of_within {s : RingState preset} (within : PrevSetStakeWithin s)
    {previous current : AttestingSet}
    (previousOk : getAttestingSet s (getPreviousEpoch s.beacon) = .ok previous)
    (currentOk : getAttestingSet s (getCurrentEpoch s.beacon) = .ok current)
    {participants : List ValidatorIndex} (distinct : participants.Nodup)
    (drawn : participants ⊆ previous.core ++ previous.orbit)
    (unique : (current.core ++ current.orbit).Nodup) :
    (participants.map fun i => (effectiveBalanceOf s i).toNat).sum ≤
      5 * ((current.core ++ current.orbit).dedup.map
        fun i => (effectiveBalanceOf s i).toNat).sum := by
  rw [List.dedup_eq_self.mpr unique]
  exact (sum_le_of_subset _ distinct drawn).trans (within previous current previousOk currentOk)

/-- A core and an orbit, each without duplicates and disjoint, list no index twice.

This is the `unique` premise of `participating_le_of_within`. L8's M5
(`processAttestingSetUpdate_orbit_nodup`, `computeUpgradeAttestingSet_orbit_nodup`, accepted by
aea8 at dbf563e1d) gives the orbit half for the sets that the update and the upgrade write; lane
E's M1/M2 give the core and the disjointness. -/
theorem nodup_core_append_orbit {set : AttestingSet} (core : set.core.Nodup)
    (orbit : set.orbit.Nodup) (apart : ∀ i ∈ set.core, i ∉ set.orbit) :
    (set.core ++ set.orbit).Nodup :=
  List.nodup_append.mpr ⟨core, orbit, fun i inCore _ inOrbit same =>
    apart i inCore (same ▸ inOrbit)⟩

/-- In whole increments: a balance at most five times another, floored at one increment, gives
`P ≤ 5 · N + 4`. -/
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

/-- On mainnet, under `PrevSetStakeWithin` through the bridge (`P ≤ 5 · N + 4` in increments), a
flag reward is below `2^36`, within the `2^38` that `C < 2^26` leaves. A penalty is below `2^33`
with no hypothesis. -/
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

end EthLib.Consensus.Ring
