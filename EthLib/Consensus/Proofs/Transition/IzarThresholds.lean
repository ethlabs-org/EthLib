module

public import EthLib.Consensus.Transition.IzarThresholds
public import EthLib.Consensus.Proofs.BalanceAlignment
public import EthLib.Consensus.Proofs.Transition.IzarValidators
public import EthLib.Consensus.Proofs.Transition.UpgradeSweepThreshold

/-!
# Proofs: the sweep thresholds that the upgrade to Izar writes

`upgrade_validators_to_izar` fixes each threshold from the Heze state, before any consolidation.

A validator with an applied self-registration takes `get_upgrade_sweep_threshold` of its record.

Any other validator takes its Heze maximum, `get_max_effective_balance`.

The source is izar/fork.md:50-134 at ethlabs-org/consensus-specs 1880af939.

Each threshold is a whole number of increments, at least `MIN_ACTIVATION_BALANCE` and at most the cap.

Each bound needs the matching bound of the Heze effective balances and of the preset's caps.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {increment minActivation maxIzar maxEffective effective : Gwei} {registered : UInt16}

/-! ## Larger of two values -/

private theorem max_of {P : Gwei → Prop} {a b : Gwei} (one : P a) (two : P b) : P (max a b) := by
  rw [UInt64.max_def]
  split
  · exact two
  · exact one

private theorem le_max_of_le_left {c a b : Gwei} (le : c ≤ a) : c ≤ max a b := by
  rw [UInt64.max_def]
  split
  · exact UInt64.le_trans le (by assumption)
  · exact le

/-! ## The threshold of one record -/

/-- **The threshold of a record is its product in range, or else the fallback.**

Either way the effective balance raises it. -/
theorem upgradeSweepThreshold_cases :
    upgradeSweepThreshold increment minActivation maxIzar maxEffective effective registered =
        max maxEffective effective ∨
      (minActivation ≤ registered.toUInt64 * increment ∧
        registered.toUInt64 * increment ≤ maxIzar ∧
        upgradeSweepThreshold increment minActivation maxIzar maxEffective effective registered =
          max (registered.toUInt64 * increment) effective) := by
  by_cases out : registered.toUInt64 * increment < minActivation ∨
      maxIzar < registered.toUInt64 * increment
  · exact .inl (upgradeSweepThreshold_of_invalid out)
  · have low : minActivation ≤ registered.toUInt64 * increment :=
      UInt64.not_lt.mp fun below => out (.inl below)
    have high : registered.toUInt64 * increment ≤ maxIzar :=
      UInt64.not_lt.mp fun above => out (.inr above)
    exact .inr ⟨low, high, upgradeSweepThreshold_of_valid low high⟩

/-- The registered threshold times a small increment is a whole number of increments. -/
private theorem product_aligned (small : increment.toNat < 2 ^ 48) :
    registered.toUInt64 * increment % increment = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, toNat_sweepThresholdProduct small]
  simp

/-- The Heze maximum of a validator has a property that both of its values have. -/
theorem getMaxEffectiveBalance_of {preset : Preset} {property : Gwei → Prop}
    (activation : property preset.MIN_ACTIVATION_BALANCE)
    (electra : property preset.MAX_EFFECTIVE_BALANCE_ELECTRA) (v : Validator) :
    property (getMaxEffectiveBalance preset v) := by
  unfold getMaxEffectiveBalance
  split
  · exact electra
  · exact activation

variable {preset : Preset} {cap : Gwei} {v : Validator} {r : ValidatorPQRegistration}

/-- **The threshold of a record is a whole number of increments.**

The increment must be below `2^48`, so the product does not wrap.

The activation balance, the Electra maximum and the effective balance must be whole increments. -/
theorem izarSweepThreshold_aligned (small : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 48)
    (aligned : MaxEffectiveBalancesAligned preset)
    (effective : v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    izarSweepThreshold preset cap v r % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold izarSweepThreshold
  rcases upgradeSweepThreshold_cases (increment := preset.EFFECTIVE_BALANCE_INCREMENT)
      (minActivation := preset.MIN_ACTIVATION_BALANCE) (maxIzar := cap)
      (maxEffective := getMaxEffectiveBalance preset v) (effective := v.effectiveBalance)
      (registered := r.sweepThreshold) with same | ⟨-, -, same⟩ <;>
    rw [same] <;>
    refine max_of (P := fun t => t % preset.EFFECTIVE_BALANCE_INCREMENT = 0) ?_ effective
  · exact getMaxEffectiveBalance_of
      (property := fun t => t % preset.EFFECTIVE_BALANCE_INCREMENT = 0) aligned.2.1 aligned.2.2 v
  · exact product_aligned small

/-- **The threshold of a record is at least `MIN_ACTIVATION_BALANCE`.** -/
theorem izarSweepThreshold_floored
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA) :
    preset.MIN_ACTIVATION_BALANCE ≤ izarSweepThreshold preset cap v r := by
  unfold izarSweepThreshold
  rcases upgradeSweepThreshold_cases (increment := preset.EFFECTIVE_BALANCE_INCREMENT)
      (minActivation := preset.MIN_ACTIVATION_BALANCE) (maxIzar := cap)
      (maxEffective := getMaxEffectiveBalance preset v) (effective := v.effectiveBalance)
      (registered := r.sweepThreshold) with same | ⟨low, -, same⟩ <;>
    rw [same] <;>
    apply le_max_of_le_left
  · exact getMaxEffectiveBalance_of (property := (preset.MIN_ACTIVATION_BALANCE ≤ ·))
      (UInt64.le_refl _) ordered v
  · exact low

/-- **The threshold of a record is at most the cap.**

The Electra maximum and the effective balance must be at most the cap. -/
theorem izarSweepThreshold_bounded
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ cap) (effective : v.effectiveBalance ≤ cap) :
    izarSweepThreshold preset cap v r ≤ cap := by
  unfold izarSweepThreshold
  rcases upgradeSweepThreshold_cases (increment := preset.EFFECTIVE_BALANCE_INCREMENT)
      (minActivation := preset.MIN_ACTIVATION_BALANCE) (maxIzar := cap)
      (maxEffective := getMaxEffectiveBalance preset v) (effective := v.effectiveBalance)
      (registered := r.sweepThreshold) with same | ⟨-, high, same⟩ <;>
    rw [same] <;>
    refine max_of (P := (· ≤ cap)) ?_ effective
  · exact getMaxEffectiveBalance_of (property := (· ≤ cap))
      (UInt64.le_trans ordered electra) electra v
  · exact high

/-! ## The record bridge -/

variable {deriveKey : Vector UInt8 48 → XMSSPubkey} {deriveVrf : Vector UInt8 48 → VRFRoot}

/-- **Each threshold after the upgrade comes from the Heze validator at its index.**

It is the Heze maximum, or the threshold of a finalized self-registration record of that index.

A consolidation record never sets one: its target differs from its validator. -/
theorem upgradeValidatorsToIzar_maxEffectiveBalance
    {threshold : Validator → ValidatorPQRegistration → Gwei} {pre : BeaconState preset .hegota}
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf threshold pre = .ok post) {i : Nat}
    {w : IzarValidator} (after : post[i]? = some w) :
    ∃ v, pre.validators.data[i]? = some v ∧
      (w.maxEffectiveBalance = getMaxEffectiveBalance preset v ∨
        ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
          r.validatorIndex = r.targetIndex ∧ r.validatorIndex.toNat = i ∧
            w.maxEffectiveBalance = threshold v r) := by
  obtain ⟨s, -, each⟩ := upgradeValidatorsToIzar_getElem? ok
  have at_i := each i
  rw [after] at at_i
  cases before : pre.validators.data[i]? with
  | none =>
    rw [before] at at_i
    simp at at_i
  | some v =>
    rw [before, Option.map_some, Option.some.injEq] at at_i
    subst at_i
    refine ⟨v, rfl, ?_⟩
    cases held : lastAppliedRegistration s
        (pre.validatorPqRegistrations (by decide)).data.toList none i with
    | none => exact .inl rfl
    | some r =>
      rcases lastAppliedRegistration_some held with start | ⟨member, applied, index⟩
      · cases start
      · unfold isAppliedRegistration at applied
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at applied
        exact .inr ⟨r, Array.mem_toList_iff.mp member, applied.2, index, rfl⟩

/-- **A registered validator takes `get_upgrade_sweep_threshold` of its record.**

Take an index whose last applied registration record is `r`, for the Heze validator `v`.

With an increment below `2^48`, the threshold on `Nat` reads the record's 16-bit field directly. -/
theorem upgradeValidatorsToIzar_threshold_toNat
    (small : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 48) {pre : BeaconState preset .hegota}
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf (izarSweepThreshold preset cap) pre =
      .ok post) {s : Slot}
    (slot : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok s) {i : Nat}
    (before : pre.validators.data[i]? = some v)
    (applied : lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
      none i = some r) :
    ∃ w, post[i]? = some w ∧ w.maxEffectiveBalance.toNat =
      max (if r.sweepThreshold.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
            preset.MIN_ACTIVATION_BALANCE.toNat ∨
          cap.toNat < r.sweepThreshold.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat then
          (getMaxEffectiveBalance preset v).toNat
        else r.sweepThreshold.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        v.effectiveBalance.toNat := by
  obtain ⟨w, found, -, -, threshold, -⟩ := upgradeValidatorsToIzar_registered ok slot before applied
  refine ⟨w, found, ?_⟩
  rw [threshold]
  unfold izarSweepThreshold
  exact toNat_upgradeSweepThreshold small

/-- A property of each Heze maximum and of each record's threshold holds for every threshold. -/
theorem upgradeValidatorsToIzar_thresholds {property : Gwei → Prop}
    {pre : BeaconState preset .hegota} {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf (izarSweepThreshold preset cap) pre =
      .ok post)
    (heze : ∀ v ∈ pre.validators.data, property (getMaxEffectiveBalance preset v))
    (record : ∀ v ∈ pre.validators.data, ∀ r : ValidatorPQRegistration,
      property (izarSweepThreshold preset cap v r)) :
    ∀ w ∈ post, property w.maxEffectiveBalance := by
  intro w member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  obtain ⟨v, before, same | ⟨r, -, -, -, same⟩⟩ :=
    upgradeValidatorsToIzar_maxEffectiveBalance ok (Array.getElem?_eq_getElem inside)
  · rw [same]
    exact heze v (Array.mem_of_getElem? before)
  · rw [same]
    exact record v (Array.mem_of_getElem? before) r

/-! ## The thresholds that the upgrade writes -/

/-- **Every threshold after the upgrade is a whole number of increments.**

The Heze effective balances must be whole increments, and the increment below `2^48`. -/
theorem upgradeValidatorsToIzar_thresholdsAligned
    (small : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 48)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    (effective : EffectiveBalancesAligned pre) {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf (izarSweepThreshold preset cap) pre =
      .ok post) :
    ∀ w ∈ post, w.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 :=
  upgradeValidatorsToIzar_thresholds
    (property := fun t => t % preset.EFFECTIVE_BALANCE_INCREMENT = 0) ok
    (fun v _ => getMaxEffectiveBalance_of
      (property := fun t => t % preset.EFFECTIVE_BALANCE_INCREMENT = 0) aligned.2.1 aligned.2.2 v)
    (fun v member _ => izarSweepThreshold_aligned small aligned (effective v member))

/-- **Every threshold after the upgrade is at least `MIN_ACTIVATION_BALANCE`.** -/
theorem upgradeValidatorsToIzar_thresholdsFloored
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {pre : BeaconState preset .hegota} {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf (izarSweepThreshold preset cap) pre =
      .ok post) :
    ∀ w ∈ post, preset.MIN_ACTIVATION_BALANCE ≤ w.maxEffectiveBalance :=
  upgradeValidatorsToIzar_thresholds (property := (preset.MIN_ACTIVATION_BALANCE ≤ ·)) ok
    (fun v _ => getMaxEffectiveBalance_of (property := (preset.MIN_ACTIVATION_BALANCE ≤ ·))
      (UInt64.le_refl _) ordered v)
    (fun _ _ _ => izarSweepThreshold_floored ordered)

/-- **Every threshold after the upgrade is at most the cap.**

The Electra maximum and the Heze effective balances must be at most the cap. -/
theorem upgradeValidatorsToIzar_thresholdsBounded
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ cap) {pre : BeaconState preset .hegota}
    (effective : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ cap)
    {post : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf (izarSweepThreshold preset cap) pre =
      .ok post) :
    ∀ w ∈ post, w.maxEffectiveBalance ≤ cap :=
  upgradeValidatorsToIzar_thresholds (property := (· ≤ cap)) ok
    (fun v _ => getMaxEffectiveBalance_of (property := (· ≤ cap))
      (UInt64.le_trans ordered electra) electra v)
    (fun v member _ => izarSweepThreshold_bounded ordered electra (effective v member))

end EthLib.Consensus
