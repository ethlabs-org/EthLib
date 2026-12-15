module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the sweep thresholds that the upgrade to PQ writes

The upgrade writes the thresholds that `process_validator_pq_registrations` returns.

An index absent from them takes `MAX_EFFECTIVE_BALANCE_ELECTRA` (fork.md :162–203 at 60f972c2b).

Each threshold is a whole number of increments when the Heze effective balances are.

It is in range when they are also at most `MAX_EFFECTIVE_BALANCE_PQ`.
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

private theorem min_aligned {a b : Gwei} (one : a % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (two : b % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    min a b % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rw [UInt64.min_def]
  split
  · exact one
  · exact two

/-- A balance less its remainder is a whole number of increments. -/
private theorem rounded_aligned (b : Gwei) :
    (b - b % preset.EFFECTIVE_BALANCE_INCREMENT) % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  have le : b % preset.EFFECTIVE_BALANCE_INCREMENT ≤ b := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_mod]
  simp [Nat.sub_mod_eq_zero_of_mod_eq]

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
    exact ⟨min_aligned vAligned (mAligned aligned), UInt64.le_trans Std.min_le_left vLe⟩
  · rw [target]
    exact ⟨min_aligned (rounded_aligned bal) (mAligned aligned),
      UInt64.le_trans Std.min_le_right (mLe ⟨caps.compounding, caps.pq⟩)⟩

/-- A move of the second loop keeps `EffectiveWithin`: the source's effective balance becomes 0. -/
private theorem EffectiveWithin.move {b b1 b2 b' : BeaconState preset .hegota}
    {source target : ValidatorIndex} {d : Gwei} {sv : Validator} {e : Epoch}
    (held : EffectiveWithin b) (inc : increaseBalance b target d = .ok b1)
    (zero : b1.setBalance source 0 = .ok b2)
    (set : b2.setValidator source
      { sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } = .ok b') :
    EffectiveWithin b' := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact EffectiveWithin.put (b := (b.putBalance _ _ _).putBalance _ _ _) held
    ⟨by simp, UInt64.zero_le⟩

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
    (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero _ set => held.move inc zero set)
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
      ⟨min_aligned (rounded_aligned bal) aligned.2.2.2, Std.min_le_right⟩
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨held.put target, insert (max_within tWithin target.1 target.2)⟩

/-! ## The alignment of the thresholds of the registration pass -/

/-- Each effective balance is a whole number of increments. -/
private def EffectiveAligned (b : BeaconState preset .hegota) : Prop :=
  ∀ v ∈ b.validators.data, v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0

private theorem max_aligned {a b : Gwei} (one : a % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (two : b % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    max a b % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rw [UInt64.max_def]
  split
  · exact two
  · exact one

/-- A write of one aligned validator keeps `EffectiveAligned`. -/
private theorem EffectiveAligned.put {b : BeaconState preset .hegota} {k : Nat}
    {inside : k < b.validators.data.size} {w : Validator} (held : EffectiveAligned b)
    (good : w.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    EffectiveAligned (b.putValidator k inside w) := by
  intro u member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held u old
  · exact good

/-- **The thresholds that `process_validator_pq_registrations` returns are whole increments.**

This is fork.md :162–203 at 60f972c2b.

The Heze effective balances must be whole increments, and so must the caps of the preset. -/
theorem processValidatorPqRegistrations_sweepThresholdsAligned
    (aligned : MaxEffectiveBalancesAligned preset) {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei}
    (effective : ∀ v ∈ pre.validators.data,
      v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → t % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  obtain ⟨credsAligned, -, good⟩ := upgradeCredentials_invariant (targets := []) EffectiveAligned
    (fun _ _ _ _ _ _ held vOk set written => by
      obtain ⟨-, eb, -⟩ := written
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      have old := held _ (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp vOk))
      refine held.put ?_
      rcases eb with same | ⟨m, -, mAligned, (⟨-, capped⟩ | ⟨-, bal, -, target⟩)⟩
      · rw [same]; exact old
      · rw [capped]; exact min_aligned old (mAligned aligned)
      · rw [target]; exact min_aligned (rounded_aligned bal) (mAligned aligned))
    effective credsOk
  have firstAligned : EffectiveAligned first :=
    (applyUpgradeConsolidations_invariant EffectiveAligned
      (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero _ set => by
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
        obtain ⟨_, rfl⟩ := setBalance_ok zero
        obtain ⟨_, rfl⟩ := setValidator_ok set
        exact EffectiveAligned.put (b := (_ : BeaconState preset .hegota).putBalance _ _ _) held
          (by simp))
      credsAligned firstFold).1
  -- The first loop records aligned thresholds.
  have recorded : ∀ (j : Nat) (t : Gwei), thresholds[j]? = some t →
      t % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
    intro j t found
    obtain ⟨-, raw, u, tOk⟩ := good j t found
    exact registrationThreshold_aligned aligned tOk
  unfold raiseThresholds at fold
  refine (foldlM_ok_invariant_of_mem (xs := thresholds.toList)
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei => EffectiveAligned st.1 ∧
      ∀ (j : Nat) (t : Gwei), st.2[j]? = some t → t % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    ?_ ⟨firstAligned, recorded⟩ fold).2
  rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ member ⟨held, inRange⟩ written
  have tAligned := recorded i t (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  -- The pass records the larger of `t` and an aligned effective balance.
  have insert {x : Gwei} (xAligned : x % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
      ∀ (j : Nat) (u : Gwei), (th.insert i x)[j]? = some u →
        u % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
    intro j u found
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rw [Option.some.inj found] at xAligned
      exact xAligned
    · exact inRange j u found
  obtain ⟨v, vOk, ⟨-, rfl, rfl⟩ | ⟨-, bal, -, set, rfl⟩⟩ := raiseThresholdStep_ok written
  · have vAligned := held v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp vOk))
    exact ⟨held, insert (max_aligned tAligned vAligned)⟩
  · have target := min_aligned (preset := preset) (rounded_aligned bal) aligned.2.2.2
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨held.put target, insert (max_aligned tAligned target)⟩

/-- **The thresholds that `process_validator_pq_registrations` returns are floored.**

Each is at least `MIN_ACTIVATION_BALANCE` (fork.md :172–174 and :194–203 at 60f972c2b).

A registered threshold is, and the raise keeps the larger of it and an effective balance. -/
theorem processValidatorPqRegistrations_sweepThresholdsFloored
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {pre merged : BeaconState preset .hegota} {out : Std.TreeMap Nat Gwei}
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → preset.MIN_ACTIVATION_BALANCE ≤ t := by
  obtain ⟨creds, thresholds, first, credsOk, -, -, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  obtain ⟨-, -, good⟩ := upgradeCredentials_invariant (targets := []) (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) trivial credsOk
  unfold raiseThresholds at fold
  refine foldlM_ok_invariant_of_mem (xs := thresholds.toList)
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      ∀ (j : Nat) (t : Gwei), st.2[j]? = some t → preset.MIN_ACTIVATION_BALANCE ≤ t)
    ?_ (fun j t found => ?_) fold
  · rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ member held written
    have tLow : preset.MIN_ACTIVATION_BALANCE ≤ t := by
      obtain ⟨-, raw, u, tOk⟩ := good i t (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
      exact le_registrationThreshold ordered tOk
    -- The pass records the larger of `t` and an effective balance.
    have insert (x : Gwei) : ∀ (j : Nat) (u : Gwei), (th.insert i (max t x))[j]? = some u →
        preset.MIN_ACTIVATION_BALANCE ≤ u := by
      intro j u found
      rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · rw [← Option.some.inj found, UInt64.max_def]
        split
        · rename_i below
          exact UInt64.le_trans tLow below
        · exact tLow
      · exact held j u found
    obtain ⟨v, -, ⟨-, -, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩ := raiseThresholdStep_ok written
    · exact insert _
    · exact insert _
  · obtain ⟨-, raw, u, tOk⟩ := good j t found
    exact le_registrationThreshold ordered tOk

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
      (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero _ set => by
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
        obtain ⟨_, rfl⟩ := setBalance_ok zero
        obtain ⟨_, rfl⟩ := setValidator_ok set
        exact EffectiveBounded.put (b := (_ : BeaconState preset .hegota).putBalance _ _ _) held
          UInt64.zero_le)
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

/-! ## The thresholds that the upgrade writes -/

/-- `compute_validators` gives each validator a threshold with a property its map's thresholds have.

`MAX_EFFECTIVE_BALANCE_ELECTRA`, which an index absent from the map takes, must have it too. -/
theorem computeValidators_sweepThreshold {property : Gwei → Prop}
    (electra : property preset.MAX_EFFECTIVE_BALANCE_ELECTRA) {delay : Epoch}
    {pre : BeaconState preset .hegota} {sweepThresholds : Std.TreeMap Nat Gwei}
    {out : Array Validator}
    (within : ∀ (i : Nat) (threshold : Gwei), sweepThresholds[i]? = some threshold →
      property threshold)
    (ok : computeValidators delay pre sweepThresholds = .ok out) :
    ∀ validator ∈ out, property validator.sweepThreshold := by
  obtain ⟨size, each⟩ := computeValidators_spec ok
  intro validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  obtain ⟨_, _, eq⟩ := each i (size ▸ inside) inside
  rw [eq, upgradeSweepThreshold_sweepThreshold, Std.TreeMap.getD_eq_getD_getElem?]
  cases found : sweepThresholds[i]? with
  | none => exact electra
  | some threshold => exact within i threshold found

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

/-- The upgrade to PQ gives each validator a sweep threshold that is a whole number of increments.

The effective balances of the Heze state must be too. -/
theorem upgradeToPq_sweepThresholdsAligned {config : Config}
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    (effective : EffectiveBalancesAligned pre)
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    SweepThresholdsAligned post := by
  obtain ⟨merged, _, mergeOk, upgraded, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp mergeOk
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  rw [named] at upgraded
  have below := processValidatorPqRegistrations_sweepThresholdsAligned
    (pre := removeUnfinalizedRegistrations pre) aligned (fun v member => effective v member) pass
  intro _ validator member
  exact computeValidators_sweepThreshold (property := fun t =>
      t % preset.EFFECTIVE_BALANCE_INCREMENT = 0) aligned.2.2.1 below
    (upgradeToPqMerged_validators upgraded) validator member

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
