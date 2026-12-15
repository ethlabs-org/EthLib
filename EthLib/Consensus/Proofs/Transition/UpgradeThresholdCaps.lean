module

public import EthLib.Consensus.Proofs.Transition.UpgradeThresholds
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the bounds of the sweep thresholds that the upgrade to PQ writes

These read the order of the preset's caps (`CapOrder`).

Each threshold is in range when the Heze effective balances are aligned and within the PQ maximum.

Each is at most `MAX_EFFECTIVE_BALANCE_PQ` when the Heze effective balances are within their bounds.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset}

/-- The default sweep threshold, `MAX_EFFECTIVE_BALANCE_ELECTRA`, is within range.

The preset orders its caps and aligns them. -/
theorem sweepThresholdWithin_electra (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) :
    SweepThresholdWithin preset preset.MAX_EFFECTIVE_BALANCE_ELECTRA :=
  ⟨aligned.2.2.1, caps.compounding, caps.pq⟩

/-! ## The thresholds of the registration pass -/

/-- Each effective balance is a whole number of increments, at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
private def EffectiveWithin (b : BeaconState preset .hegota) : Prop :=
  ∀ v ∈ b.validators.data, v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ

/-- The larger of a threshold in range and an effective balance within the PQ cap is in range. -/
private theorem max_within {t e : Gwei} (held : SweepThresholdWithin preset t)
    (aligned : e % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (le : e ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) : SweepThresholdWithin preset (max t e) := by
  rw [UInt64.max_def]
  split
  · rename_i below
    exact ⟨aligned, UInt64.le_trans held.2.1 below, le⟩
  · exact held

/-- A write of one validator within the bound keeps `EffectiveWithin`. -/
private theorem EffectiveWithin.put {b : BeaconState preset .hegota} {k : Nat}
    {inside : k < b.validators.data.size} {w : Validator} (held : EffectiveWithin b)
    (within : w.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      w.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) :
    EffectiveWithin (b.putValidator k inside w) := by
  intro u member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held u old
  · exact within

/-- A write of the first or third loop keeps `EffectiveWithin`.

It keeps an effective balance or caps it.

Or it sets a target's to its balance in whole increments, capped. -/
private theorem EffectiveWithin.write (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration} {b b' : BeaconState preset .hegota}
    {i : ValidatorIndex} {v w : Validator} (held : EffectiveWithin b)
    (vOk : getValidator b i = .ok v) (set : b.setValidator i w = .ok b')
    (written : ThresholdWrite targets registered b i v w) : EffectiveWithin b' := by
  obtain ⟨-, eb, -⟩ := written
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  obtain ⟨vAligned, vLe⟩ := held v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp vOk))
  refine held.put ?_
  rcases eb with same | ⟨m, mLe, mAligned, (⟨-, capped⟩ | ⟨-, bal, -, target⟩)⟩
  · rw [same]; exact ⟨vAligned, vLe⟩
  · rw [capped]
    exact ⟨aligned_min vAligned (mAligned aligned), UInt64.le_trans Std.min_le_left vLe⟩
  · rw [target]
    exact ⟨aligned_min (aligned_rounded bal) (mAligned aligned),
      UInt64.le_trans Std.min_le_right (mLe ⟨caps.compounding, caps.pq⟩)⟩

/-- A transfer of the second loop keeps `EffectiveWithin`.

The source's effective balance falls to its remainder in whole increments, or stays. -/
private theorem EffectiveWithin.move {b b1 b2 b' : BeaconState preset .hegota}
    {source target : ValidatorIndex} {d bal : Gwei} {sv : Validator} {e : Epoch}
    (held : EffectiveWithin b) (inc : increaseBalance b target d = .ok b1)
    (dec : decreaseBalance b1 source d = .ok b2) (svOk : getValidator b2 source = .ok sv)
    (set : b2.setValidator source (sourceRecord preset e bal sv) = .ok b') :
    EffectiveWithin b' := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  unfold decreaseBalance at dec
  simp only [bind_ok_iff] at dec
  obtain ⟨_, -, zero⟩ := dec
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  obtain ⟨svAligned, svLe⟩ := held sv (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp svOk))
  refine EffectiveWithin.put (b := (b.putBalance _ _ _).putBalance _ _ _) held ?_
  unfold sourceRecord
  split <;> exact ⟨aligned_min svAligned (aligned_rounded bal),
    UInt64.le_trans Std.min_le_left svLe⟩

/-- **The thresholds that `process_validator_pq_registrations` returns are in range.**

This is fork.md :162–203 at 60f972c2b.

Take the Heze effective balances to be whole increments, at most `MAX_EFFECTIVE_BALANCE_PQ`.

Each threshold is a registered one in range, or the Heze maximum.

The upgrade raises it to the effective balance of its validator after the merge.

A merge target's effective balance is its balance in whole increments, capped. -/
theorem processValidatorPqRegistrations_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei}
    (within : ∀ v ∈ pre.validators.data,
      v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
        v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → SweepThresholdWithin preset t := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  obtain ⟨credsWithin, -, good⟩ := upgradeCredentials_invariant (targets := []) EffectiveWithin
    (fun _ _ _ _ _ _ held vOk set written => held.write caps aligned vOk set written)
    within credsOk
  have firstWithin : EffectiveWithin first := (applyUpgradeConsolidations_invariant EffectiveWithin
    (fun _ _ _ _ _ _ _ _ _ _ _ held inc dec svOk _ _ set => held.move inc dec svOk set)
    credsWithin firstFold).1
  -- The first loop records thresholds in range.
  have recorded : ∀ (j : Nat) (t : Gwei), thresholds[j]? = some t →
      SweepThresholdWithin preset t := by
    intro j t found
    obtain ⟨-, raw, u, tOk⟩ := good j t found
    exact ⟨registrationThreshold_aligned aligned tOk, le_registrationThreshold caps.compounding tOk,
      registrationThreshold_le ⟨caps.compounding, caps.pq⟩ tOk⟩
  unfold raiseThresholds at fold
  refine (foldlM_ok_invariant_of_mem (xs := thresholds.toList)
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei => EffectiveWithin st.1 ∧
      ∀ (j : Nat) (t : Gwei), st.2[j]? = some t → SweepThresholdWithin preset t)
    ?_ ⟨firstWithin, recorded⟩ fold).2
  rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ member ⟨held, inRange⟩ written
  have tWithin := recorded i t (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  -- The pass records the larger of `t` and an effective balance within the bound.
  have insert {x : Gwei} (xWithin : SweepThresholdWithin preset x) :
      ∀ (j : Nat) (u : Gwei), (th.insert i x)[j]? = some u → SweepThresholdWithin preset u := by
    intro j u found
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rw [Option.some.inj found] at xWithin
      exact xWithin
    · exact inRange j u found
  obtain ⟨v, vOk, ⟨-, rfl, rfl⟩ | ⟨-, bal, -, set, rfl⟩⟩ := raiseThresholdStep_ok written
  · obtain ⟨vAligned, vLe⟩ := held v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp vOk))
    exact ⟨held, insert (max_within tWithin vAligned vLe)⟩
  · have target : (min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT)
        preset.MAX_EFFECTIVE_BALANCE_PQ) % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
        min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ ≤
          preset.MAX_EFFECTIVE_BALANCE_PQ :=
      ⟨aligned_min (aligned_rounded bal) aligned.2.2.2, Std.min_le_right⟩
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨held.put target, insert (max_within tWithin target.1 target.2)⟩

/-! ## The bound of the thresholds of the registration pass -/

/-- Each effective balance is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
private def EffectiveBounded (b : BeaconState preset .hegota) : Prop :=
  ∀ v ∈ b.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ

/-- A write of one validator within the PQ maximum keeps `EffectiveBounded`. -/
private theorem EffectiveBounded.put {b : BeaconState preset .hegota} {k : Nat}
    {inside : k < b.validators.data.size} {w : Validator} (held : EffectiveBounded b)
    (good : w.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) :
    EffectiveBounded (b.putValidator k inside w) := by
  intro u member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held u old
  · exact good

private theorem max_bounded {a b : Gwei} (one : a ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (two : b ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) : max a b ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  rw [UInt64.max_def]
  split
  · exact two
  · exact one

/-- **The thresholds that `process_validator_pq_registrations` returns are bounded.**

Each is at most `MAX_EFFECTIVE_BALANCE_PQ` (fork.md :162–203 at 60f972c2b).

The Heze effective balances must be at most it too.

A registered threshold is, and the raise keeps the larger of it and such an effective balance. -/
theorem processValidatorPqRegistrations_sweepThresholdsBounded (caps : CapOrder preset)
    {pre merged : BeaconState preset .hegota} {out : Std.TreeMap Nat Gwei}
    (effective : ∀ v ∈ pre.validators.data,
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  obtain ⟨credsBounded, -, good⟩ := upgradeCredentials_invariant (targets := []) EffectiveBounded
    (fun _ _ _ _ _ _ held vOk set written => by
      obtain ⟨-, eb, -⟩ := written
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      have old := held _ (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp vOk))
      refine held.put ?_
      rcases eb with same | ⟨m, mLe, -, (⟨-, capped⟩ | ⟨-, bal, -, target⟩)⟩
      · rw [same]; exact old
      · rw [capped]; exact UInt64.le_trans Std.min_le_left old
      · rw [target]; exact UInt64.le_trans Std.min_le_right (mLe ⟨caps.compounding, caps.pq⟩))
    effective credsOk
  have firstBounded : EffectiveBounded first :=
    (applyUpgradeConsolidations_invariant EffectiveBounded
      (fun _ _ _ _ _ _ _ _ _ _ _ held inc dec svOk _ _ set => by
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
        unfold decreaseBalance at dec
        simp only [bind_ok_iff] at dec
        obtain ⟨_, -, zero⟩ := dec
        obtain ⟨_, rfl⟩ := setBalance_ok zero
        obtain ⟨_, rfl⟩ := setValidator_ok set
        -- The source's effective balance only falls.
        have old := held _ (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp svOk))
        refine EffectiveBounded.put (b := (_ : BeaconState preset .hegota).putBalance _ _ _) held ?_
        unfold sourceRecord
        split <;> exact UInt64.le_trans Std.min_le_left old)
      credsBounded firstFold).1
  -- The first loop records bounded thresholds.
  have recorded : ∀ (j : Nat) (t : Gwei), thresholds[j]? = some t →
      t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
    intro j t found
    obtain ⟨-, raw, u, tOk⟩ := good j t found
    exact registrationThreshold_le ⟨caps.compounding, caps.pq⟩ tOk
  unfold raiseThresholds at fold
  refine (foldlM_ok_invariant_of_mem (xs := thresholds.toList)
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei => EffectiveBounded st.1 ∧
      ∀ (j : Nat) (t : Gwei), st.2[j]? = some t → t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    ?_ ⟨firstBounded, recorded⟩ fold).2
  rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ member ⟨held, inRange⟩ written
  have tLe := recorded i t (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  -- The pass records the larger of `t` and a bounded effective balance.
  have insert {x : Gwei} (xLe : x ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) :
      ∀ (j : Nat) (u : Gwei), (th.insert i x)[j]? = some u →
        u ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
    intro j u found
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rw [Option.some.inj found] at xLe
      exact xLe
    · exact inRange j u found
  obtain ⟨v, vOk, ⟨-, rfl, rfl⟩ | ⟨-, bal, -, set, rfl⟩⟩ := raiseThresholdStep_ok written
  · have vLe := held v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp vOk))
    exact ⟨held, insert (max_bounded tLe vLe)⟩
  · have target : min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT)
        preset.MAX_EFFECTIVE_BALANCE_PQ ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := Std.min_le_right
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨held.put target, insert (max_bounded tLe target)⟩

/-! ## The bounds of the thresholds that the upgrade writes -/

/-- `compute_validators` gives each validator a threshold in range when its map holds only such.

The range of each threshold of the map is the premise `within`, which the caller's map must prove.

An index absent from the map takes `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem computeValidators_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {delay : Epoch}
    {pre : BeaconState preset .hegota} {sweepThresholds : Std.TreeMap Nat Gwei}
    {out : Array Validator}
    (within : ∀ (i : Nat) (threshold : Gwei), sweepThresholds[i]? = some threshold →
      SweepThresholdWithin preset threshold)
    (ok : computeValidators delay pre sweepThresholds = .ok out) :
    ∀ validator ∈ out, SweepThresholdWithin preset validator.sweepThreshold :=
  computeValidators_sweepThreshold (sweepThresholdWithin_electra caps aligned) within ok

/-- The upgrade to PQ gives each validator a sweep threshold at most `MAX_EFFECTIVE_BALANCE_PQ`.

The effective balances of the Heze state must be within their bounds. -/
theorem upgradeToPq_sweepThresholdsBounded {config : Config} (caps : CapOrder preset)
    {pre : BeaconState preset .hegota}
    (capped : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ capBoundAt preset .hegota v)
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    SweepThresholdsBounded post := by
  obtain ⟨merged, _, mergeOk, upgraded, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp mergeOk
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  rw [named] at upgraded
  -- At Heze every bound is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
  have electra : capMaxAt preset .hegota ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
    have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
    have pectra : Fork.pectra ≤ Fork.hegota := by decide
    simp only [capMaxAt, notPq, pectra, ↓reduceIte]
    exact caps.pq
  have below := processValidatorPqRegistrations_sweepThresholdsBounded
    (pre := removeUnfinalizedRegistrations pre) caps (fun v member =>
      UInt64.le_trans (capped v member)
        (UInt64.le_trans (capBoundAt_le_capMaxAt_of_lt_pq caps (by decide) v) electra)) pass
  intro _ validator member
  exact computeValidators_sweepThreshold (property := fun t =>
      t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) caps.pq below
    (upgradeToPqMerged_validators upgraded) validator member

end EthLib.Consensus
