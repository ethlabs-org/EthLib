module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the sweep thresholds that the upgrade to PQ writes

The upgrade writes the thresholds that `process_validator_pq_registrations` returns.

An index absent from them takes `MAX_EFFECTIVE_BALANCE_ELECTRA` (fork.md :162–203 at 60f972c2b).

Each threshold is a whole number of increments when the Heze effective balances are.

Each is at least `MIN_ACTIVATION_BALANCE`.

The bounds that read the preset's caps are in `UpgradeThresholdCaps`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset}

/-! ## Whole numbers of increments -/

/-- The smaller of two whole numbers of increments is a whole number of increments. -/
theorem aligned_min {a b : Gwei} (one : a % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (two : b % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    min a b % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rw [UInt64.min_def]
  split
  · exact one
  · exact two

/-- The Heze maximum of a validator has a property that both of its values have. -/
theorem getMaxEffectiveBalance_of {property : Gwei → Prop}
    (activation : property preset.MIN_ACTIVATION_BALANCE)
    (electra : property preset.MAX_EFFECTIVE_BALANCE_ELECTRA) (v : Validator) :
    property (getMaxEffectiveBalance preset v) := by
  unfold getMaxEffectiveBalance
  split
  · exact electra
  · exact activation

/-! ## The alignment of the thresholds of the registration pass -/
private theorem max_aligned {a b : Gwei} (one : a % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (two : b % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    max a b % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rw [UInt64.max_def]
  split
  · exact two
  · exact one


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
  obtain ⟨_, _, _, credsOk, _, _, fold⟩ := processValidatorPqRegistrations_ok ok
  rw [raiseThresholds_fixed fold]
  exact upgradeCredentials_thresholds credsOk (fun x => x % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (fun x => x % preset.EFFECTIVE_BALANCE_INCREMENT = 0) effective
    (fun _ _ _ resolved old => max_aligned (registrationThreshold_aligned aligned resolved) old)

/-- **The thresholds that `process_validator_pq_registrations` returns are floored.**

Each is at least `MIN_ACTIVATION_BALANCE` (fork.md :172–174 and :194–203 at 60f972c2b).

The pre-fill effective balance can only increase the resolved request. -/
theorem processValidatorPqRegistrations_sweepThresholdsFloored
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {pre merged : BeaconState preset .hegota} {out : Std.TreeMap Nat Gwei}
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → preset.MIN_ACTIVATION_BALANCE ≤ t := by
  obtain ⟨_, _, _, credsOk, _, _, fold⟩ := processValidatorPqRegistrations_ok ok
  rw [raiseThresholds_fixed fold]
  refine upgradeCredentials_thresholds credsOk (fun _ => True)
    (fun t => preset.MIN_ACTIVATION_BALANCE ≤ t) (fun _ _ => trivial) ?_
  intro raw v t resolved _
  have low := le_registrationThreshold ordered resolved
  rw [UInt64.max_def]
  split
  · exact UInt64.le_trans low (by assumption)
  · exact low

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

end EthLib.Consensus
