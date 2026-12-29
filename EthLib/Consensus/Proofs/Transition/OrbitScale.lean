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

From PQ, `scaleOrbitDeltas` scales each unslashed orbit validator's reward and penalty by `C / K`.

Here `C = orbitCandidateCount`, `K` is the size of the whole orbit, and the division rounds down.

A slashed orbit member keeps its entries (PQ `process_rewards_and_penalties` at spec 1880af939).

It uses checked `uint64` arithmetic.

Ported from the ring model at aa6657bd7.

- `scaleOrbitDeltas_ok_iff`: the pass reads the previous epoch's set itself.
  Assume that read and an orbit without duplicates.
  Then the pass succeeds exactly when two conditions hold.
  Every orbit index resolves to a validator.
  Each unslashed orbit index is inside both arrays with `d * C < 2^64` for its two deltas `d`.
  It returns `scaledAtUnslashed`.
  Each unslashed orbit entry becomes `d * C / K`.
  Every other entry stays, slashed members included.
  `scaleOrbitDeltas_ok` and `scaleOrbitDeltas_eq_of_ok` are its two directions.
- `scaledAt` scales every orbit entry.
  It is a pure array function, and the issuance bounds below are stated on it.
- `fit_of_lt`: `C < 2^26` and `d < 2^38` give `d * C < 2^64`.
- `length_le_of_nodup`: take distinct indices inside the registry.
  Then `C` is at most the registry size.
- `penalty_lt_mainnet`: a flag penalty is below `2^33` on mainnet, with no stake-ratio hypothesis.
  It still takes the cap, the floor and the weight.
- `PrevSetStakeWithin` is a named scenario assumption, with ratio 5.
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

/-- Whether the validator at `index` is in the registry and not slashed.

The pass scales an orbit member's deltas only then. -/
def isUnslashedAt (state : BeaconState preset fork) (index : ValidatorIndex) : Bool :=
  match state.validators.data[index.toNat]? with
  | some validator => !validator.slashed
  | none => false

/-- The orbit indices whose validator is in the registry and not slashed, in orbit order. -/
def AttestingSet.unslashedOrbit (state : BeaconState preset fork) (set : AttestingSet preset) :
    List ValidatorIndex :=
  set.orbit.data.toList.filter (isUnslashedAt state)

/-- A delta array after the pass: the entry at each unslashed orbit index is scaled once.

Every other entry stays, slashed orbit members included.

The divisor is still the full orbit size `K`, as in `scaled`. -/
def AttestingSet.scaledAtUnslashed (state : BeaconState preset fork) (set : AttestingSet preset)
    (deltas : Array Gwei) : Array Gwei :=
  deltas.mapIdx fun j d =>
    if j ∈ (set.unslashedOrbit state).map (·.toNat) then set.scaled d else d

/-- An index is an unslashed orbit index when it is in the orbit and its validator is unslashed. -/
theorem AttestingSet.mem_unslashedOrbit {state : BeaconState preset fork}
    {set : AttestingSet preset} {i : ValidatorIndex} :
    i ∈ set.unslashedOrbit state ↔ i ∈ set.orbit.data ∧
      ∃ validator, state.validators.data[i.toNat]? = some validator ∧
        validator.slashed = false := by
  unfold AttestingSet.unslashedOrbit isUnslashedAt
  rw [List.mem_filter, Array.mem_toList_iff]
  cases state.validators.data[i.toNat]? <;> simp

/-- Writing `f` of an entry at `n`, then rewriting at the indices of `L`, rewrites at `n :: L`. -/
private theorem mapIdx_setIfInBounds (a : Array Gwei) (f : Gwei → Gwei) (L : List Nat) {n : Nat}
    (inside : n < a.size) (fresh : n ∉ L) :
    ((a.setIfInBounds n (f a[n]!)).mapIdx fun j d => if j ∈ L then f d else d) =
      a.mapIdx fun j d => if j ∈ n :: L then f d else d := by
  apply Array.ext (by simp)
  intro j inside₁ _
  simp only [Array.size_mapIdx, Array.size_setIfInBounds] at inside₁
  by_cases same : n = j
  · subst same
    simp [getElem!_def, Array.getElem?_eq_getElem inside, fresh]
  · rw [Array.getElem_mapIdx, Array.getElem_mapIdx]
    rw [Array.getElem_setIfInBounds_ne inside₁ same]
    simp [List.mem_cons, Ne.symm same]

/-- A fold over distinct indices that rewrites with `f` two arrays at the indices that scale.

It succeeds exactly when each step's condition holds on the start's entries.

It then returns the start rewritten at those indices. -/
private theorem foldlM_rewrite_iff {ε : Type}
    (g : RewardsAndPenalties → ValidatorIndex → Except ε RewardsAndPenalties)
    (f : Gwei → Gwei) (fit : Gwei → Prop) (resolves : ValidatorIndex → Prop)
    (scales : ValidatorIndex → Bool)
    -- A step needs `resolves i`, and when `i` scales, both entries inside and fitting.
    -- It rewrites both entries when `i` scales, and keeps both arrays otherwise.
    (step : ∀ (r p : Array Gwei) (i : ValidatorIndex) (out : RewardsAndPenalties),
      g { rewards := r, penalties := p } i = .ok out ↔ resolves i ∧
        (scales i → i.toNat < r.size ∧ i.toNat < p.size ∧ fit r[i.toNat]! ∧ fit p[i.toNat]!) ∧
        out = if scales i then
          { rewards := r.setIfInBounds i.toNat (f r[i.toNat]!)
            penalties := p.setIfInBounds i.toNat (f p[i.toNat]!) }
        else { rewards := r, penalties := p }) :
    -- Take a list with no repeated index, two arrays and a result.
    ∀ (l : List ValidatorIndex) (r p : Array Gwei) (out : RewardsAndPenalties), l.Nodup →
      (l.foldlM g { rewards := r, penalties := p } = .ok out ↔ (∀ i ∈ l, resolves i) ∧
        (∀ i ∈ l, scales i → i.toNat < r.size ∧ i.toNat < p.size ∧ fit r[i.toNat]! ∧
          fit p[i.toNat]!) ∧
        out =
          { rewards := r.mapIdx fun j d => if j ∈ (l.filter scales).map (·.toNat) then f d else d
            penalties :=
              p.mapIdx fun j d => if j ∈ (l.filter scales).map (·.toNat) then f d else d })
  | [], r, p, out, _ => by
    have keep : ∀ a : Array Gwei, (a.mapIdx fun _ d => d) = a := fun a =>
      Array.ext (by simp) fun j _ _ => by simp
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, true_and, List.filter_nil, List.map_nil, ↓reduceIte,
      keep]
    exact eq_comm
  | i :: rest, r, p, out, nodup => by
    obtain ⟨notRest, restNodup⟩ := List.nodup_cons.mp nodup
    have apart : ∀ i' ∈ rest, i.toNat ≠ i'.toNat := fun i' member same =>
      notRest (UInt64.toNat_inj.mp same ▸ member)
    have fresh : i.toNat ∉ (rest.filter scales).map (·.toNat) := by
      simp only [List.mem_map, List.mem_filter, not_exists, not_and]
      intro i' member same
      exact apart i' member.1 same.symm
    have later := foldlM_rewrite_iff g f fit resolves scales step rest
    rw [List.foldlM_cons]
    cases stepped : g { rewards := r, penalties := p } i with
    | error e =>
      simp only [bind, Except.bind, reduceCtorEq, false_iff, not_and]
      intro resolved cond
      have := (step r p i _).mpr
        ⟨resolved i List.mem_cons_self, cond i List.mem_cons_self, rfl⟩
      rw [stepped] at this
      cases this
    | ok x =>
      obtain ⟨resI, condI, rfl⟩ := (step r p i x).mp stepped
      simp only [bind, Except.bind]
      cases scaling : scales i
      · -- A step that does not scale keeps both arrays.
        simp only [Bool.false_eq_true, ↓reduceIte, later r p out restNodup,
          List.forall_mem_cons, List.filter_cons, scaling, false_implies, true_and, resI]
      · -- A step that scales rewrites `i`, which no later index reads.
        obtain ⟨inR, inP, fitR, fitP⟩ := condI scaling
        simp only [↓reduceIte, later _ _ out restNodup, Array.size_setIfInBounds,
          mapIdx_setIfInBounds r f _ inR fresh, mapIdx_setIfInBounds p f _ inP fresh,
          List.forall_mem_cons, List.filter_cons, scaling, List.map_cons, resI, true_and,
          forall_const, inR, inP, fitR, fitP]
        have read : ∀ (a : Array Gwei) (v : Gwei), ∀ i' ∈ rest,
            (a.setIfInBounds i.toNat v)[i'.toNat]! = a[i'.toNat]! := by
          intro a v i' member
          simp [getElem!_def, apart i' member]
        constructor
        · rintro ⟨resolved, cond, rfl⟩
          refine ⟨resolved, fun i' member scaled => ?_, rfl⟩
          have := cond i' member scaled
          rwa [read r _ i' member, read p _ i' member] at this
        · rintro ⟨resolved, cond, rfl⟩
          refine ⟨resolved, fun i' member scaled => ?_, rfl⟩
          rw [read r _ i' member, read p _ i' member]
          exact cond i' member scaled

/-- Assume the read of the previous epoch's set and a distinct orbit.

Then the orbit scaling of a flag succeeds exactly when two conditions hold.

Every orbit index resolves, and each unslashed one fits.

It then returns the arrays scaled at the unslashed orbit indices only.

So says PQ `process_rewards_and_penalties` at 1880af939, izar/beacon-chain.md:1986–1990. -/
theorem scaleOrbitDeltas_ok_iff (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (set : AttestingSet preset) (rewards penalties : Array Gwei)
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (nodup : set.orbit.data.toList.Nodup) {out : RewardsAndPenalties} :
    -- The scaling succeeds with `out` exactly when the parts below hold.
    scaleOrbitDeltas state pq { rewards, penalties } = .ok out ↔
      -- Every orbit index resolves to a validator of the registry.
      (∀ i ∈ set.orbit.data, i.toNat < state.validators.data.size) ∧
      -- Each unslashed orbit index is inside both arrays, and both its deltas times `C` fit.
      -- A slashed member's entries are not read, so they need neither.
      (∀ i ∈ set.unslashedOrbit state, i.toNat < rewards.size ∧ i.toNat < penalties.size ∧
        (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧
        (penalties[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64) ∧
      -- Each unslashed orbit entry becomes `d * C / K`; slashed members and others stay.
      out = { rewards := set.scaledAtUnslashed state rewards
              penalties := set.scaledAtUnslashed state penalties } := by
  -- The pass reads the previous epoch's set itself.
  simp only [scaleOrbitDeltas, liftAccessor, read, Except.mapError, bind, Except.bind,
    ← Array.foldlM_toList]
  by_cases empty : set.orbit.data = #[]
  · -- An empty orbit leaves both arrays.
    have keep : ∀ a : Array Gwei, (a.mapIdx fun _ d => d) = a := fun a =>
      Array.ext (by simp) fun j _ _ => by simp
    simp only [AttestingSet.scaledAtUnslashed, AttestingSet.unslashedOrbit, empty,
      Array.toList_empty, List.foldlM, List.filter_nil, List.map_nil, List.not_mem_nil,
      ↓reduceIte, keep, pure, Except.pure, Except.ok.injEq, Array.not_mem_empty,
      IsEmpty.forall_iff, implies_true, true_and]
    exact eq_comm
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
  rw [foldlM_rewrite_iff _ set.scaled (fun d => d.toNat * set.orbitCandidateCount.toNat < 2 ^ 64)
    (fun i => i.toNat < state.validators.data.size) (isUnslashedAt state) ?step
    set.orbit.data.toList rewards penalties out nodup]
  · simp only [AttestingSet.scaledAtUnslashed, AttestingSet.unslashedOrbit, List.mem_filter,
      Array.mem_toList_iff, and_imp]
    exact Iff.rfl
  case step =>
    intro r p i out
    unfold getValidator isUnslashedAt
    cases found : state.validators.data[i.toNat]? with
    | none =>
      have outside := Array.getElem?_eq_none_iff.mp found
      simp only [reduceCtorEq, false_iff, not_and]
      intro resolved
      omega
    | some validator =>
      have resolved : i.toNat < state.validators.data.size :=
        (Array.getElem?_eq_some_iff.mp found).1
      cases slashed : validator.slashed
      · -- An unslashed member's two entries are scaled.
        simp only [slashed, Bool.not_false, ↓reduceIte, resolved, true_and, forall_const,
          Bool.false_eq_true]
        rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
        by_cases inR : i.toNat < r.size
        · by_cases inP : i.toNat < p.size
          · by_cases fitR : (r[i.toNat]'inR).toNat * set.orbitCandidateCount.toNat <
                18446744073709551616 <;>
              by_cases fitP : (p[i.toNat]'inP).toNat * set.orbitCandidateCount.toNat <
                18446744073709551616 <;>
              simp [inR, inP, fitR, fitP, liftArith, mulChecked, divChecked, converted, positive,
                AttestingSet.scaled, Array.setIfInBounds_def, Except.mapError, pure, Except.pure,
                eq_comm]
          · by_cases fitR : (r[i.toNat]'inR).toNat * set.orbitCandidateCount.toNat <
                18446744073709551616 <;>
              simp [inR, inP, fitR, liftArith, mulChecked, divChecked, converted, positive,
                Except.mapError, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · simp [inR, throw, throwThe, MonadExceptOf.throw]
      · -- A slashed member keeps both arrays.
        simp [slashed, resolved, pure, Except.pure, eq_comm]

/-- From the premises below, the orbit scaling of a flag succeeds.

Each unslashed orbit entry becomes `d * C / K`, and every other entry stays.

The premises are those of `scaleOrbitDeltas_ok_iff`, split. -/
theorem scaleOrbitDeltas_ok (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (set : AttestingSet preset) (rewards penalties : Array Gwei)
    -- The attesting set of the previous epoch is `set`.
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    -- The orbit has no repeated member.
    (nodup : set.orbit.data.toList.Nodup)
    -- Every orbit index resolves to a validator of the registry.
    (resolves : ∀ i ∈ set.orbit.data, i.toNat < state.validators.data.size)
    -- Each unslashed orbit index is inside both arrays.
    (inside : ∀ i ∈ set.unslashedOrbit state, i.toNat < rewards.size ∧ i.toNat < penalties.size)
    -- At each such index, both deltas times the candidate count fit 64 bits.
    (fits : ∀ i ∈ set.unslashedOrbit state,
      (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧
        (penalties[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64) :
    -- The scaling succeeds, and scales both arrays at the unslashed orbit indices.
    scaleOrbitDeltas state pq { rewards, penalties } =
      .ok { rewards := set.scaledAtUnslashed state rewards
            penalties := set.scaledAtUnslashed state penalties } :=
  (scaleOrbitDeltas_ok_iff state pq set rewards penalties read nodup).mpr
    ⟨resolves, fun i member => ⟨(inside i member).1, (inside i member).2, (fits i member).1,
      (fits i member).2⟩, rfl⟩

/-- Conversely, a successful orbit scaling returns the arrays scaled at unslashed members.

It also gives that every orbit index resolves to a validator.

Its checked products give `d * C < 2^64` for each unslashed orbit delta. -/
theorem scaleOrbitDeltas_eq_of_ok (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (set : AttestingSet preset) (rewards penalties : Array Gwei)
    -- The attesting set of the previous epoch is `set`.
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    -- The orbit has no repeated member.
    (nodup : set.orbit.data.toList.Nodup) {out : RewardsAndPenalties}
    -- The scaling succeeds with `out`.
    (ok : scaleOrbitDeltas state pq { rewards, penalties } = .ok out) :
    -- The result has both arrays scaled at the unslashed orbit indices.
    out = { rewards := set.scaledAtUnslashed state rewards
            penalties := set.scaledAtUnslashed state penalties } ∧
      -- Every orbit index resolves to a validator of the registry.
      (∀ i ∈ set.orbit.data, i.toNat < state.validators.data.size) ∧
      -- Each unslashed orbit index is inside both arrays.
      ∀ i ∈ set.unslashedOrbit state, i.toNat < rewards.size ∧ i.toNat < penalties.size ∧
        -- Its reward times the candidate count fits 64 bits.
        (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 ∧
        -- So does its penalty.
        (penalties[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64 :=
  have facts := (scaleOrbitDeltas_ok_iff state pq set rewards penalties read nodup).mp ok
  ⟨facts.2.2, facts.1, facts.2.1⟩

/-! ## The issuance of the orbit -/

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

/-! ## The fit -/

/-- `C < 2^26` and `d < 2^38` give `d * C < 2^64`, the fit that `scaleOrbitDeltas_ok` asks. -/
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

/-! ## The largest orbit delta -/

/-- On mainnet, a flag penalty `⌊b · w / 64⌋` is below `2^33`.

The base reward is `b = ⌊eb / INC⌋ · ⌊INC · BASE_REWARD_FACTOR / isqrt total⌋`.

Assume the effective balance is at most 8192 ETH.

That is above `MAX_EFFECTIVE_BALANCE_ELECTRA` (2048 ETH), so the bound covers every fork's cap.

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

/-- **Named ring scenario assumption, with ratio 5.**

The previous epoch's set holds at most five times the stake of the current epoch's.

It is a scenario assumption, not a law.

Honest departures from a thin set can break any fixed ratio.

For example, a set of 160 ETH followed by one of 32 ETH defeats 2×.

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

/-- **The bridge.**

Assume `PrevSetStakeWithin` and successful reads of the two sets.

Take a participating balance drawn without duplicates from the previous set.

Then it is at most five times the current set's balance, summed without duplicates.

The current set has no duplicates.

The membership laws M1 and M2 give that for the core and core/orbit disjointness.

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

The membership laws M1 and M2 give the core and the disjointness. -/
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
