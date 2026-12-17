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

/-- The Heze maximum of any validator is within range.

The preset orders its caps and aligns them. -/
theorem sweepThresholdWithin_getMaxEffectiveBalance (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (v : Validator) :
    SweepThresholdWithin preset (getMaxEffectiveBalance preset v) :=
  getMaxEffectiveBalance_of (property := SweepThresholdWithin preset)
    ⟨aligned.2.1, UInt64.le_refl _, UInt64.le_trans caps.compounding caps.pq⟩
    (sweepThresholdWithin_electra caps aligned) v

/-! ## The thresholds of the registration pass -/

/-- The larger of a threshold in range and an effective balance within the PQ cap is in range. -/
private theorem max_within {t e : Gwei} (held : SweepThresholdWithin preset t)
    (aligned : e % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (le : e ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) : SweepThresholdWithin preset (max t e) := by
  rw [UInt64.max_def]
  split
  · rename_i below
    exact ⟨aligned, UInt64.le_trans held.2.1 below, le⟩
  · exact held

/-- **The thresholds that `process_validator_pq_registrations` returns are in range.**

This is fork.md :162–203 at 60f972c2b.

Take the Heze effective balances to be whole increments, at most `MAX_EFFECTIVE_BALANCE_PQ`.

Each threshold is a registered one in range, or the Heze maximum.

The pre-fill effective balance sets a floor before any transfer. -/
theorem processValidatorPqRegistrations_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei}
    (within : ∀ v ∈ pre.validators.data,
      v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
        v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → SweepThresholdWithin preset t := by
  obtain ⟨_, _, _, credsOk, _, _, fold⟩ := processValidatorPqRegistrations_ok ok
  rw [raiseThresholds_fixed fold]
  refine upgradeCredentials_thresholds credsOk
    (fun e => e % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      e ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) (SweepThresholdWithin preset) within ?_
  intro raw v t resolved old
  exact max_within ⟨registrationThreshold_aligned aligned resolved,
    le_registrationThreshold caps.compounding resolved,
    registrationThreshold_le ⟨caps.compounding, caps.pq⟩ resolved⟩ old.1 old.2

/-! ## The bound of the thresholds of the registration pass -/

private theorem max_bounded {a b : Gwei} (one : a ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (two : b ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) : max a b ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  rw [UInt64.max_def]
  split
  · exact two
  · exact one

/-- **The thresholds that `process_validator_pq_registrations` returns are bounded.**

Each is at most `MAX_EFFECTIVE_BALANCE_PQ` (fork.md :162–203 at 60f972c2b).

The Heze effective balances must be at most it too.

Both inputs to the maximum meet this bound. -/
theorem processValidatorPqRegistrations_sweepThresholdsBounded (caps : CapOrder preset)
    {pre merged : BeaconState preset .hegota} {out : Std.TreeMap Nat Gwei}
    (effective : ∀ v ∈ pre.validators.data,
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → t ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  obtain ⟨_, _, _, credsOk, _, _, fold⟩ := processValidatorPqRegistrations_ok ok
  rw [raiseThresholds_fixed fold]
  exact upgradeCredentials_thresholds credsOk (· ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (· ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) effective (fun _ _ _ resolved old =>
      max_bounded (registrationThreshold_le ⟨caps.compounding, caps.pq⟩ resolved) old)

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
