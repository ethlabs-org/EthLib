import PqRing.OrbitIssuance
import PqRing.Departure
import EthLib.Consensus.Proofs.Transition.RewardDeltas

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {s : RingState preset} {set : AttestingSet}
  {eligible : List ValidatorIndex} {i : ValidatorIndex}

/-- At fa80959a1 the eligibility scan visits registry positions, not arbitrary attesting-set
entries. The registry size bound makes the conversion of a position to `ValidatorIndex` exact. -/
theorem eligible_iff (fits : s.beacon.validators.data.size ≤ 2 ^ 64)
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (ok : getEligibleValidatorIndices s = .ok eligible) :
    i ∈ eligible ↔ ∃ v, s.beacon.validators.data[i.toNat]? = some v ∧
      (i ∈ set.core ∨ i ∈ set.orbit ∨
        (v.slashed = true ∧ (getPreviousEpoch s.beacon).toNat + 1 < v.withdrawableEpoch.toNat)) := by
  have orbit := orbit_mem_eligible read ok (index := i)
  unfold getEligibleValidatorIndices at ok
  obtain ⟨active, ha, next, hn, done⟩ := (by simpa only [bind_ok_iff] using ok)
  unfold getActiveValidatorIndices at ha
  rw [read] at ha
  cases ha
  have hn := (addChecked_ok_iff.mp (mapError_ok_iff.mp hn)).2
  simp only [UInt64.toNat_one] at hn
  cases done
  constructor
  · intro h
    obtain ⟨⟨v, j⟩, at_j, out⟩ := List.mem_filterMap.mp h
    have at_j := List.mem_zipIdx_iff_getElem?.mp at_j
    simp at at_j
    split at out <;> try contradiction
    rename_i cond
    cases out
    have lt := (Array.getElem?_eq_some_iff.mp at_j).1
    have hj : j.toUInt64.toNat = j := Nat.mod_eq_of_lt (by omega)
    refine ⟨v, hj.symm ▸ at_j, ?_⟩
    simpa [UInt64.lt_iff_toNat_lt, hn, or_assoc] using cond
  · rintro ⟨v, at_i, h⟩
    rcases h with core | orb | slashed
    · refine List.mem_filterMap.mpr ⟨(v, i.toNat), List.mem_zipIdx_iff_getElem?.mpr (by simp [at_i]), ?_⟩
      simp [core]
    · exact orbit orb (Array.getElem?_eq_some_iff.mp at_i).1
    · refine List.mem_filterMap.mpr ⟨(v, i.toNat), List.mem_zipIdx_iff_getElem?.mpr (by simp [at_i]), ?_⟩
      simp [slashed.1, UInt64.lt_iff_toNat_lt, hn, slashed.2]

#print axioms eligible_iff

private abbrev DeltaPair := Array Gwei × Array Gwei

/-- Neither a reward nor a penalty at `i`, with the same default as `applyAllDeltas`. -/
def zeroAt (i : ValidatorIndex) (d : Array Gwei × Array Gwei) :=
  (d.1.getD i.toNat 0, d.2.getD i.toNat 0) = (0, 0)

private theorem flagFold {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {marked : Array Bool}
    {base part active : Gwei} {out : DeltaPair} {size : Nat} (away : i ∉ eligible)
    (ok : eligible.foldlM (addFlagDelta s.beacon flag marked base part active)
      (Array.replicate size 0, Array.replicate size 0) = .ok out) : zeroAt i out := by
  refine foldlM_ok_invariant_of_mem (zeroAt i) (fun d j d' hj hd step => ?_) ?_ ok
  · have ne : i.toNat ≠ j.toNat := fun eq => away ((UInt64.toNat_inj.mp eq).symm ▸ hj)
    exact (addFlagDelta_getD_of_ne step ne).trans hd
  · exact Prod.ext (replicate_getD_zero ..) (replicate_getD_zero ..)

private theorem inactivityFold {config : Config} {marked : Array Bool} {out : Array Gwei}
    {size : Nat} (away : i ∉ eligible)
    (ok : eligible.foldlM (addInactivityScorePenalty config s.beacon (by decide) marked)
      (Array.replicate size 0) = .ok out) : out.getD i.toNat 0 = 0 := by
  refine foldlM_ok_invariant_of_mem (fun a : Array Gwei => a.getD i.toNat 0 = 0)
    (fun d j d' hj hd step => ?_) (replicate_getD_zero ..) ok
  have ne : i.toNat ≠ j.toNat := fun eq => away ((UInt64.toNat_inj.mp eq).symm ▸ hj)
  exact (addInactivityScorePenalty_getD_of_ne step ne).trans hd

private theorem zeroFold (ds : List DeltaPair) (h : ∀ d ∈ ds, zeroAt i d) (b : Gwei) :
    ds.foldl (fun x d => saturatingSub (x + d.1.getD i.toNat 0) (d.2.getD i.toNat 0)) b = b := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨r, p⟩ := Prod.mk.inj (h d List.mem_cons_self)
    rw [List.foldl_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), r, p]
    simp [saturatingSub]
    exact Eq.symm

theorem flag_zero_of_ineligible {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {out : DeltaPair}
    (scan : getEligibleValidatorIndices s = .ok eligible) (away : i ∉ eligible)
    (ok : getFlagIndexDeltas s flag = .ok out) : zeroAt i out := by
  simp only [getFlagIndexDeltas, scan, ok_bind, bind_ok_iff] at ok
  obtain ⟨_, _, _, _, _, _, _, _, fold⟩ := ok
  exact flagFold away (mapError_ok_iff.mp fold)

theorem inactivity_zero_of_ineligible {config : Config} {out : DeltaPair}
    (scan : getEligibleValidatorIndices s = .ok eligible) (away : i ∉ eligible)
    (ok : getInactivityPenaltyDeltas config s = .ok out) : zeroAt i out := by
  simp only [getInactivityPenaltyDeltas, scan, ok_bind, bind_ok_iff] at ok
  obtain ⟨_, _, _, fold, done⟩ := ok
  cases done
  exact Prod.ext (replicate_getD_zero ..) (inactivityFold away (mapError_ok_iff.mp fold))

private theorem scaleOther {xs ys : List Gwei} {j : ValidatorIndex} (ne : i ≠ j)
    (ok : scaleOne set xs j = .ok ys) : ys[i.toNat]? = xs[i.toNat]? := by
  unfold scaleOne at ok
  split at ok <;> try contradiction
  obtain ⟨_, _, done⟩ := bind_ok_iff.mp ok
  cases done
  simp [List.getElem?_set]
  exact fun h => (ne (UInt64.toNat_inj.mp h).symm).elim

/-- Each array applied by the reward pass is zero off the eligible list, even after scaling. -/
theorem generated_zero_of_ineligible {config : Config} {ds : List (List Gwei × List Gwei)}
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (scan : getEligibleValidatorIndices s = .ok eligible) (away : i ∉ eligible)
    (inside : i.toNat < s.beacon.validators.data.size)
    (generated : getRewardsAndPenaltiesDeltas config s = .ok ds) :
    ∀ d ∈ ds, zeroAt i (d.1.toArray, d.2.toArray) := by
  unfold getRewardsAndPenaltiesDeltas at generated
  obtain ⟨flags, scaled, rest⟩ := bind_ok_iff.mp generated
  obtain ⟨⟨r,p⟩, inactive, done⟩ := bind_ok_iff.mp rest
  cases done
  intro d hd
  rcases List.mem_append.mp hd with hf | hi
  · obtain ⟨flag, _, one⟩ := mapM_ok_mem scaled d hf
    obtain ⟨⟨rawR,rawP⟩, raw, scale⟩ := bind_ok_iff.mp one
    have init := flag_zero_of_ineligible scan away raw
    have fold := scaleOrbitOf_of_ok read scale
    refine foldlM_ok_invariant_of_mem
      (fun x : List Gwei × List Gwei => zeroAt i (x.1.toArray, x.2.toArray))
      (fun x j y mem hx step => ?_) (by simpa using init) fold
    have ne : i ≠ j := fun eq => away (orbit_mem_eligible read scan (eq ▸ mem) inside)
    obtain ⟨_, rOk, _, pOk, done⟩ := (by simpa only [bind_ok_iff] using step)
    cases done
    simpa only [zeroAt, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      scaleOther ne rOk, scaleOther ne pOk]
      using hx
  · obtain rfl := List.mem_singleton.mp hi
    simpa using inactivity_zero_of_ineligible scan away inactive

/-- At the processing epoch after an unslashed validator was absent from both core and orbit,
it receives no epoch flag delta or inactivity penalty. Moving from core to orbit does not
qualify, re-entry restores membership eligibility, and block income is outside this result. -/
theorem departed_zero {config : Config} {ds : List (List Gwei × List Gwei)} {v : Validator}
    (fits : s.beacon.validators.data.size ≤ 2 ^ 64)
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (scan : getEligibleValidatorIndices s = .ok eligible)
    (found : s.beacon.validators.data[i.toNat]? = some v) (clean : v.slashed = false)
    (core : i ∉ set.core) (orbit : i ∉ set.orbit)
    (generated : getRewardsAndPenaltiesDeltas config s = .ok ds) :
    ∀ d ∈ ds, zeroAt i (d.1.toArray, d.2.toArray) := by
  apply generated_zero_of_ineligible read scan _ (Array.getElem?_eq_some_iff.mp found).1 generated
  rw [eligible_iff fits read scan]
  simp [found, clean, core, orbit]

/-- If the supplied arrays are precisely the generator's arrays for this opening state,
the ledger charges no epoch reward change to an ineligible validator. -/
theorem departure_reward_zero {config : Config} {checks : SignatureChecks}
    (e : DepartureTrace.EpochCredits preset config checks) (same : e.start = s.beacon)
    {ds : List (List Gwei × List Gwei)} (generated : getRewardsAndPenaltiesDeltas config s = .ok ds)
    (applied : e.deltas = ds.map fun d => (d.1.toArray, d.2.toArray))
    (read : getAttestingSet s (getPreviousEpoch s.beacon) = .ok set)
    (scan : getEligibleValidatorIndices s = .ok eligible) (away : i ∉ eligible)
    (inside : i.toNat < e.start.validators.data.size) (b : Gwei) : e.rewardChange i.toNat b = 0 := by
  rw [same] at inside
  unfold DepartureTrace.EpochCredits.rewardChange
  rw [zeroFold _ (i := i) (by
    rw [applied]; intro x hx
    obtain ⟨d, mem, rfl⟩ := List.mem_map.mp hx
    exact generated_zero_of_ineligible read scan away inside generated d mem)]
  simp

#print axioms flag_zero_of_ineligible
#print axioms inactivity_zero_of_ineligible
#print axioms generated_zero_of_ineligible
#print axioms departed_zero
#print axioms departure_reward_zero

end EthLib.Consensus.Ring
