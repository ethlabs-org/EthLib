import PqRing.Model
import EthLib.Base.Except
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64

/-!
# Ring: deterministic orbit issuance (L6, #13 r554, r559, r564, r574, r589, r591, r599)

For one flag, the orbit's scaled rewards sum to at most `C · r`, for every draw of the orbit.

The scaling is `scaleOrbitDeltas`, the spec's `scale_orbit_deltas` at [fa80959a1].

[fa80959a1]: https://github.com/ethlabs-org/consensus-specs/blob/fa80959a1/specs/_features/pq/beacon-chain.md
-/

-- `C` is `orbit_candidate_count` and `K` is `len(orbit)`.
--
-- Expected values and the spread of the draw are not stated, by rule (r551).
--
-- Inactivity penalties are not an input of `scaleOrbitDeltas`, so they are not scaled.
--
-- The totality of the scaling pass is group 1's row (r571, r574).
--
-- These bounds discharge neither `PrevSetStakeWithin`, nor the upstream delta premise, nor
-- run-level rewards totality (r599).

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-- The deltas after the orbit's positions are scaled by `count / length`; other positions stay.
-/
def scaledDeltas (orbit : List ValidatorIndex) (count length : Nat) (deltas : List Gwei) :
    List Gwei :=
  deltas.mapIdx fun j d =>
    if orbit.any (·.toNat == j) then (d.toNat * count / length).toUInt64 else d

/-- One position of the scaling pass: the spec's `Gwei(delta * count // len(orbit))`. -/
def scaleOne (set : AttestingSet) (deltas : List Gwei) (index : ValidatorIndex) :
    Except RingError (List Gwei) := do
  let some delta := deltas[index.toNat]? | throw (.positionOutOfRange index deltas.length)
  let scaled ← arith (do
    divChecked (← mulChecked delta set.orbitCandidateCount) set.orbit.length.toUInt64)
  return deltas.set index.toNat scaled

/-- The fold of `scaleOne` over an attesting set's orbit, on rewards and penalties alike. -/
def scaleOrbitOf (set : AttestingSet) (rewards penalties : List Gwei) :
    Except RingError (List Gwei × List Gwei) :=
  set.orbit.foldlM (init := (rewards, penalties)) fun deltas index => do
    return (← scaleOne set deltas.1 index, ← scaleOne set deltas.2 index)

/-- The scaling pass reads the previous epoch's set, then folds `scaleOne` over its orbit (D5). -/
theorem scaleOrbitDeltas_eq_bind (s : RingState preset) (rewards penalties : List Gwei) :
    scaleOrbitDeltas s rewards penalties =
      getAttestingSet s (getPreviousEpoch s.beacon) >>= fun set =>
        scaleOrbitOf set rewards penalties := by
  rfl

/-- A successful pass is the fold over the orbit of the previous epoch's set. -/
theorem scaleOrbitOf_of_ok {s : RingState preset} {set : AttestingSet}
    {rewards penalties rewards' penalties' : List Gwei}
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (ok : scaleOrbitDeltas s rewards penalties = .ok (rewards', penalties')) :
    scaleOrbitOf set rewards penalties = .ok (rewards', penalties') := by
  rw [scaleOrbitDeltas_eq_bind] at ok
  obtain ⟨read', readOk, fold⟩ := bind_ok_iff.mp ok
  rw [read] at readOk
  cases readOk
  exact fold

/-- A successful step reads a position inside the list and writes `d · C / K` there. -/
theorem scaleOne_ok {set : AttestingSet} {deltas after : List Gwei} {index : ValidatorIndex}
    (short : set.orbit.length < 2 ^ 64) (ok : scaleOne set deltas index = .ok after) :
    ∃ inside : index.toNat < deltas.length, after = deltas.set index.toNat
      ((deltas[index.toNat].toNat * set.orbitCandidateCount.toNat /
        set.orbit.length).toUInt64) := by
  unfold scaleOne at ok
  split at ok
  swap
  · cases ok
  rename_i delta read
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨scaled, computed, done⟩ := bind_ok_iff.mp ok
  cases done
  obtain ⟨product, productOk, quotient⟩ := bind_ok_iff.mp (mapError_ok_iff.mp computed)
  obtain ⟨-, value⟩ := divChecked_ok_iff.mp quotient
  obtain ⟨fits, productValue⟩ := mulChecked_ok_iff.mp productOk
  refine ⟨inside, ?_⟩
  congr 1
  apply UInt64.toNat_inj.mp
  have length : set.orbit.length.toUInt64.toNat = set.orbit.length :=
    UInt64.toNat_ofNat_of_lt' short
  rw [value, productValue, length, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits)]

/-- Scaling nothing keeps the deltas. -/
theorem scaledDeltas_nil (count length : Nat) (deltas : List Gwei) :
    scaledDeltas [] count length deltas = deltas := by
  apply List.ext_getElem (by simp [scaledDeltas])
  intro j _ _
  simp [scaledDeltas]

/-- Scaling one position first, then the rest, scales them all, if the rest omits that position.
-/
theorem scaledDeltas_cons {orbit : List ValidatorIndex} {index : ValidatorIndex}
    (fresh : index ∉ orbit) (count length : Nat) (deltas : List Gwei)
    (inside : index.toNat < deltas.length) :
    scaledDeltas orbit count length (deltas.set index.toNat
        ((deltas[index.toNat].toNat * count / length).toUInt64)) =
      scaledDeltas (index :: orbit) count length deltas := by
  apply List.ext_getElem (by simp [scaledDeltas])
  intro j _ _
  simp only [scaledDeltas, List.getElem_mapIdx, List.getElem_set, List.any_cons]
  by_cases same : index.toNat = j
  · subst j
    have absent : orbit.any (·.toNat == index.toNat) = false := by
      simp only [List.any_eq_false, beq_iff_eq]
      intro other member equal
      exact fresh (UInt64.toNat_inj.mp equal ▸ member)
    simp [absent]
  · have differs : (index.toNat == j) = false := by simpa using same
    simp [same, differs]

/-- A successful pass over a list without duplicates scales each of its positions once. -/
theorem foldlM_scaleOne {set : AttestingSet} (short : set.orbit.length < 2 ^ 64) :
    ∀ (orbit : List ValidatorIndex) (rewards penalties rewards' penalties' : List Gwei),
      orbit.Nodup →
      orbit.foldlM (init := (rewards, penalties)) (fun deltas index => do
          return (← scaleOne set deltas.1 index, ← scaleOne set deltas.2 index)) =
        .ok (rewards', penalties') →
      rewards' = scaledDeltas orbit set.orbitCandidateCount.toNat set.orbit.length rewards ∧
        penalties' =
          scaledDeltas orbit set.orbitCandidateCount.toNat set.orbit.length penalties
  | [], rewards, penalties, rewards', penalties', _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨(scaledDeltas_nil _ _ _).symm, (scaledDeltas_nil _ _ _).symm⟩
  | index :: orbit, rewards, penalties, rewards', penalties', nodup, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨middle, middle'⟩, step, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨first, firstOk, step⟩ := bind_ok_iff.mp step
    obtain ⟨second, secondOk, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    obtain ⟨inside, rfl⟩ := scaleOne_ok short firstOk
    obtain ⟨inside', rfl⟩ := scaleOne_ok short secondOk
    obtain ⟨rfl, rfl⟩ := foldlM_scaleOne short orbit _ _ _ _ tail rest
    exact ⟨scaledDeltas_cons fresh _ _ _ inside, scaledDeltas_cons fresh _ _ _ inside'⟩

/-- A successful scaling pass writes `d · C / K` at each orbit position and keeps the others.

The orbit has no duplicates (lane E's row) and fewer than `2^64` members. -/
theorem scaleOrbitDeltas_eq {s : RingState preset} {set : AttestingSet}
    {rewards penalties rewards' penalties' : List Gwei}
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (nodup : set.orbit.Nodup) (short : set.orbit.length < 2 ^ 64)
    (ok : scaleOrbitDeltas s rewards penalties = .ok (rewards', penalties')) :
    rewards' = scaledDeltas set.orbit set.orbitCandidateCount.toNat set.orbit.length rewards ∧
      penalties' =
        scaledDeltas set.orbit set.orbitCandidateCount.toNat set.orbit.length penalties := by
  exact foldlM_scaleOne short set.orbit rewards penalties rewards' penalties' nodup
    (scaleOrbitOf_of_ok read ok)

/-- A position outside the orbit, such as a core validator's, keeps its delta. -/
theorem scaledDeltas_of_not_mem {orbit : List ValidatorIndex} {j : Nat}
    (outside : ∀ index ∈ orbit, index.toNat ≠ j) (count length : Nat) (deltas : List Gwei) :
    (scaledDeltas orbit count length deltas)[j]? = deltas[j]? := by
  have absent : ¬∃ index, index ∈ orbit ∧ index.toNat = j :=
    fun ⟨index, member, same⟩ => outside index member same
  simp [scaledDeltas, List.getElem?_mapIdx, absent]

/-- A sum over a list of terms each at most `m` is at most its length times `m`. -/
theorem sum_map_le {α : Type} {f : α → Nat} {m : Nat} :
    ∀ {list : List α}, (∀ x ∈ list, f x ≤ m) → (list.map f).sum ≤ list.length * m
  | [], _ => by simp
  | x :: rest, each => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have head := each x List.mem_cons_self
    have tail := sum_map_le fun y member => each y (List.mem_cons_of_mem x member)
    omega

/-- A scaled orbit delta is at most `r · count / length` when the unscaled one is at most `r`. -/
theorem scaledDeltas_orbit_le {orbit : List ValidatorIndex} {count length r : Nat}
    {deltas : List Gwei} {index : ValidatorIndex} (member : index ∈ orbit)
    (bounded : (deltas[index.toNat]?.getD 0).toNat ≤ r) :
    ((scaledDeltas orbit count length deltas)[index.toNat]?.getD 0).toNat ≤ r * count / length := by
  have present : orbit.any (·.toNat == index.toNat) = true :=
    List.any_eq_true.mpr ⟨index, member, beq_self_eq_true _⟩
  rw [scaledDeltas, List.getElem?_mapIdx]
  cases read : deltas[index.toNat]? with
  | none => simp
  | some d =>
    rw [read, Option.getD_some] at bounded
    simp only [Option.map_some, present, ↓reduceIte, Option.getD_some, Nat.toUInt64_eq,
      UInt64.toNat_ofNat']
    exact Nat.le_trans (Nat.mod_le _ _)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ bounded))

/-- **Orbit issuance for one flag.** The orbit's scaled deltas sum to at most `C · r`.

Here `r` bounds each unscaled orbit delta; the bound holds for every draw of the orbit. -/
theorem orbitIssuance_le {orbit : List ValidatorIndex} {count r : Nat} {deltas : List Gwei}
    (bounded : ∀ index ∈ orbit, (deltas[index.toNat]?.getD 0).toNat ≤ r) :
    (orbit.map fun index =>
        ((scaledDeltas orbit count orbit.length deltas)[index.toNat]?.getD 0).toNat).sum ≤
      count * r := by
  have each : ∀ index ∈ orbit,
      ((scaledDeltas orbit count orbit.length deltas)[index.toNat]?.getD 0).toNat ≤
        r * count / orbit.length :=
    fun index member => scaledDeltas_orbit_le member (bounded index member)
  calc _ ≤ orbit.length * (r * count / orbit.length) := sum_map_le each
    _ ≤ r * count := Nat.mul_div_le _ _
    _ = count * r := Nat.mul_comm _ _

/-- **Orbit issuance after a successful pass.** For one flag it is at most `C · r`.

Here `r` bounds each unscaled orbit reward. -/
theorem scaleOrbitDeltas_issuance_le {s : RingState preset} {set : AttestingSet}
    {rewards penalties rewards' penalties' : List Gwei} {r : Nat}
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (nodup : set.orbit.Nodup) (short : set.orbit.length < 2 ^ 64)
    (ok : scaleOrbitDeltas s rewards penalties = .ok (rewards', penalties'))
    (bounded : ∀ index ∈ set.orbit, (rewards[index.toNat]?.getD 0).toNat ≤ r) :
    (set.orbit.map fun index => (rewards'[index.toNat]?.getD 0).toNat).sum ≤
      set.orbitCandidateCount.toNat * r := by
  rw [(scaleOrbitDeltas_eq read nodup short ok).1]
  exact orbitIssuance_le bounded

/-- After a successful pass, a position outside the orbit keeps its reward and its penalty.

A core validator is such a position: the core and the orbit are disjoint (lane E's M2). -/
theorem scaleOrbitDeltas_of_not_mem {s : RingState preset} {set : AttestingSet}
    {rewards penalties rewards' penalties' : List Gwei} {j : Nat}
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (nodup : set.orbit.Nodup) (short : set.orbit.length < 2 ^ 64)
    (ok : scaleOrbitDeltas s rewards penalties = .ok (rewards', penalties'))
    (outside : ∀ index ∈ set.orbit, index.toNat ≠ j) :
    rewards'[j]? = rewards[j]? ∧ penalties'[j]? = penalties[j]? := by
  obtain ⟨rfl, rfl⟩ := scaleOrbitDeltas_eq read nodup short ok
  exact ⟨scaledDeltas_of_not_mem outside _ _ _, scaledDeltas_of_not_mem outside _ _ _⟩

/-- An orbit member of the previous epoch's set is eligible, so its flag deltas are computed (D12).
-/
theorem orbit_mem_eligible {s : RingState preset} {set : AttestingSet}
    {eligible : List ValidatorIndex} {index : ValidatorIndex}
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (computed : getEligibleValidatorIndices s = .ok eligible)
    (member : index ∈ set.orbit) (inside : index.toNat < s.beacon.validators.data.size) :
    index ∈ eligible := by
  unfold getEligibleValidatorIndices at computed
  obtain ⟨attesting, attestingOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨next, -, done⟩ := bind_ok_iff.mp rest
  cases done
  unfold getActiveValidatorIndices at attestingOk
  rw [read] at attestingOk
  cases attestingOk
  refine List.mem_filterMap.mpr ⟨(s.beacon.validators.data[index.toNat], index.toNat), ?_, ?_⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simp [inside])
  · simp only [UInt64.ofNat_toNat]
    simp [member]

/-- With `k` participating increments per active one at most, a flag reward is `≤ k · b · w / D`.

The reward is `b · w · participating / (active · D)`, counting increments. -/
theorem flagReward_le {base weight participating active denominator k : Nat}
    (ratio : participating ≤ k * active) :
    base * weight * participating / (active * denominator) ≤ k * base * weight / denominator := by
  rcases Nat.eq_zero_or_pos active with zero | positive
  · simp [zero]
  calc base * weight * participating / (active * denominator)
      ≤ base * weight * (k * active) / (active * denominator) :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ ratio)
    _ = k * base * weight / denominator := by
        rw [show base * weight * (k * active) = active * (k * base * weight) by
            simp only [Nat.mul_comm, Nat.mul_left_comm],
          Nat.mul_div_mul_left _ _ positive]

/-- **Orbit issuance in the spec's terms:** `C · k · base_reward(bMax) · weight / D` for one flag.

Each orbit reward is at most the flag reward of `addFlagDelta`, which is 0 on a miss or a leak.

The base reward per increment is the model's `getBaseRewardPerIncrement`, on all active stake (D6).

Each orbit effective balance is at most `bMax`.

The ratio `participating ≤ k · active` is an arithmetic premise; the factor of the bound is `k`.

Its bridge from `PrevSetStakeWithin` (r589) is group 1's (aa6657bd7): `P ≤ 5N + 4`.

That gives `k = 9` for every `N ≥ 1`, and `k = 6` once `N ≥ 4`. -/
theorem orbitIssuance_le_baseReward {s : RingState preset} {set : AttestingSet}
    {rewards penalties rewards' penalties' : List Gwei}
    {effective : ValidatorIndex → Nat} {bMax increment weight participating active k : Nat}
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (nodup : set.orbit.Nodup) (short : set.orbit.length < 2 ^ 64)
    (ok : scaleOrbitDeltas s rewards penalties = .ok (rewards', penalties'))
    {perIncrement : Gwei} (rate : getBaseRewardPerIncrement s = .ok perIncrement)
    (reward : ∀ index ∈ set.orbit, ∀ per : Gwei, getBaseRewardPerIncrement s = .ok per →
      (rewards[index.toNat]?.getD 0).toNat ≤
        effective index / increment * per.toNat * weight * participating /
          (active * WEIGHT_DENOMINATOR.toNat))
    (largest : ∀ index ∈ set.orbit, effective index ≤ bMax)
    (ratio : participating ≤ k * active) :
    (set.orbit.map fun index => (rewards'[index.toNat]?.getD 0).toNat).sum ≤
      set.orbitCandidateCount.toNat *
        (k * (bMax / increment * perIncrement.toNat) * weight / WEIGHT_DENOMINATOR.toNat) := by
  refine scaleOrbitDeltas_issuance_le read nodup short ok fun index member => ?_
  refine Nat.le_trans (reward index member perIncrement rate) ?_
  refine Nat.le_trans (flagReward_le ratio) (Nat.div_le_div_right ?_)
  have base : effective index / increment * perIncrement.toNat ≤
      bMax / increment * perIncrement.toNat :=
    Nat.mul_le_mul_right _ (Nat.div_le_div_right (largest index member))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ base)

end EthLib.Consensus.Ring
