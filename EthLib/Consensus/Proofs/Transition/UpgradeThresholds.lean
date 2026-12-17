module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the sweep thresholds that the upgrade to Izar writes

The upgrade fixes the threshold of each valid self-registration before any transfer.

It is the larger of the resolved request and the validator's effective balance at that point.

The transfers change neither the thresholds nor any credentials, and no pass after them does.

An index absent from the thresholds takes its Heze maximum, `get_max_effective_balance`.

This is `upgrade_to_izar` (izar/fork.md:441–448 at 9950691c4).

Its thresholds come from `get_upgrade_sweep_threshold` (:206–218), before the transfers (:129–150).

`compute_validators` writes them (:232–276).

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

private theorem max_aligned {a b : Gwei} (one : a % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (two : b % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    max a b % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rw [UInt64.max_def]
  split
  · exact two
  · exact one

/-- The Heze maximum of a validator has a property that both of its values have. -/
theorem getMaxEffectiveBalance_of {property : Gwei → Prop}
    (activation : property preset.MIN_ACTIVATION_BALANCE)
    (electra : property preset.MAX_EFFECTIVE_BALANCE_ELECTRA) (v : Validator) :
    property (getMaxEffectiveBalance preset v) := by
  unfold getMaxEffectiveBalance
  split
  · exact electra
  · exact activation

/-! ## The thresholds fixed before the transfers -/

/-- **`process_validator_pq_registrations` returns the thresholds fixed before any transfer.**

The threshold of position `i` is the larger of a resolved request and the effective balance of `v`.

Here `v` is the validator at position `i` of the state the pass starts from, before any transfer. -/
theorem processValidatorPqRegistrations_threshold_eq {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei}
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) {i : Nat} {t : Gwei}
    (found : out[i]? = some t) :
    ∃ v raw resolved, pre.validators.data[i]? = some v ∧
      registrationThreshold preset raw v = .ok resolved ∧ t = max resolved v.effectiveBalance := by
  unfold processValidatorPqRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨⟨creds, thresholds⟩, credsOk, ⟨_, _⟩, -, ok⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨-, rfl⟩ := ok
  unfold upgradeCredentials at credsOk
  rw [← Array.foldlM_toList] at credsOk
  -- The first loop writes no validator, so each recorded threshold reads the initial state.
  refine (foldlM_ok_invariant (b := (pre, ∅))
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei =>
      st.1 = pre ∧ ∀ (j : Nat) (u : Gwei), st.2[j]? = some u →
        ∃ v raw resolved, pre.validators.data[j]? = some v ∧
          registrationThreshold preset raw v = .ok resolved ∧ u = max resolved v.effectiveBalance)
    ?_ ⟨rfl, ?_⟩ credsOk).2 i t found
  · rintro ⟨b, th⟩ r ⟨b', th'⟩ ⟨same, good⟩ step
    dsimp only at same good
    subst same
    unfold upgradeCredentialsStep at step
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
    obtain ⟨v, vOk, resolved, resolvedOk, rfl, rfl⟩ := step
    refine ⟨rfl, fun j u recorded => ?_⟩
    rw [Std.TreeMap.getElem?_insert] at recorded
    split at recorded
    · rename_i key
      have key : r.validatorIndex.toNat = j := by simpa using key
      subst key
      exact ⟨v, _, resolved, getValidator_eq_ok_iff.mp vOk, resolvedOk,
        (Option.some.inj recorded).symm⟩
    · exact good j u recorded
  · intro j u recorded
    rw [Std.TreeMap.getElem?_emptyc] at recorded
    cases recorded

/-- A property of initial effective balances and resolved requests lifts to the fixed thresholds.

`processValidatorPqRegistrations_threshold_eq` states each threshold. -/
theorem processValidatorPqRegistrations_thresholds {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei} (E P : Gwei → Prop)
    (initial : ∀ v ∈ pre.validators.data, E v.effectiveBalance)
    (combine : ∀ raw v t, registrationThreshold preset raw v = .ok t →
      E v.effectiveBalance → P (max t v.effectiveBalance))
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → P t := by
  intro i t found
  obtain ⟨v, raw, resolved, at_i, resolvedOk, rfl⟩ :=
    processValidatorPqRegistrations_threshold_eq ok found
  exact combine raw v resolved resolvedOk (initial v (Array.mem_of_getElem? at_i))

/-! ## The alignment and the floor of the fixed thresholds -/

/-- **The thresholds that `process_validator_pq_registrations` returns are whole increments.**

The Heze effective balances must be whole increments, and so must the caps of the preset. -/
theorem processValidatorPqRegistrations_sweepThresholdsAligned
    (aligned : MaxEffectiveBalancesAligned preset) {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei}
    (effective : ∀ v ∈ pre.validators.data,
      v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → t % preset.EFFECTIVE_BALANCE_INCREMENT = 0 :=
  processValidatorPqRegistrations_thresholds (fun x => x % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (fun x => x % preset.EFFECTIVE_BALANCE_INCREMENT = 0) effective
    (fun _ _ _ resolved old => max_aligned (registrationThreshold_aligned aligned resolved) old) ok

/-- **The thresholds that `process_validator_pq_registrations` returns are floored.**

Each is at least `MIN_ACTIVATION_BALANCE`, as the resolved request is.

The effective balance can only raise it. -/
theorem processValidatorPqRegistrations_sweepThresholdsFloored
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {pre merged : BeaconState preset .hegota} {out : Std.TreeMap Nat Gwei}
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → preset.MIN_ACTIVATION_BALANCE ≤ t := by
  refine processValidatorPqRegistrations_thresholds (fun _ => True)
    (fun t => preset.MIN_ACTIVATION_BALANCE ≤ t) (fun _ _ => trivial) ?_ ok
  intro raw v t resolved _
  have low := le_registrationThreshold ordered resolved
  rw [UInt64.max_def]
  split
  · exact UInt64.le_trans low (by assumption)
  · exact low

/-! ## The thresholds that the upgrade writes -/

/-- `compute_validators` gives each validator a threshold with a property its map's thresholds have.

An index absent from the map takes its Heze maximum, so both values of that maximum need it too. -/
theorem computeValidators_sweepThreshold {property : Gwei → Prop}
    (heze : ∀ v : Validator, property (getMaxEffectiveBalance preset v)) {delay : Epoch}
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
  | none => exact heze _
  | some threshold => exact within i threshold found

/-- The upgrade to Izar gives each validator a sweep threshold that is a whole number of increments.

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
      t % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (getMaxEffectiveBalance_of (property := fun t => t % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
      aligned.2.1 aligned.2.2.1) below
    (upgradeToPqMerged_validators upgraded) validator member

end EthLib.Consensus
