module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
public import EthLib.Consensus.Transition.UpgradeIzar

/-!
# Proofs: what the direct upgrade to Izar exits

The upgrade from Heze to Izar exits each legacy validator (`initiate_legacy_validator_exits`).

A legacy validator holds the key that anyone can derive from its BLS key.

So nobody can sign for it.

A slashed validator and one that is already withdrawable keep their dates.

Any other takes an exit at the upgrade epoch `F` at the latest.

It also takes a withdrawable epoch at `F + delay` or later.

This file states those dates, what leaves the active set, and the order of the new epochs.

The upgrade also moves balances and queue entries, so no theorem here conserves the balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config}

/-! ## The dates of the validators -/

/-- A validator that is not legacy keeps its dates. -/
theorem upgradeToIzar1880_dates_of_not_legacy {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (notLegacy : IzarUpgrade.legacy v w = false) :
    w.slashed = v.slashed ∧ w.activationEpoch = v.activationEpoch ∧
      w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨slashed, -, activation, exit, withdraw⟩ := each i v w before after
  simp only [notLegacy, Bool.false_eq_true, ↓reduceIte] at exit withdraw
  exact ⟨slashed, activation, exit, withdraw⟩

/-- A legacy validator that is slashed, or withdrawable before the upgrade epoch, keeps them. -/
theorem upgradeToIzar1880_dates_of_retired {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w)
    (retired : v.slashed = true ∨ v.withdrawableEpoch < getCurrentEpoch pre) :
    w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨-, -, -, exit, withdraw⟩ := each i v w before after
  have same : legacyValidatorExit (getCurrentEpoch pre)
      (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v v = v := by
    rcases retired with slashed | withdrawn
    · exact legacyValidatorExit_slashed slashed
    · exact legacyValidatorExit_withdrawn withdrawn
  by_cases legacy : IzarUpgrade.legacy v w = true
  · simp only [legacy, ↓reduceIte, same] at exit withdraw
    exact ⟨exit, withdraw⟩
  · simp only [legacy, Bool.false_eq_true, ↓reduceIte] at exit withdraw
    exact ⟨exit, withdraw⟩

/-- A legacy validator that has not initiated an exit exits at the upgrade epoch. -/
theorem upgradeToIzar1880_dates_of_unexited {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (legacy : IzarUpgrade.legacy v w = true)
    (unslashed : v.slashed = false) (notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch)
    (unexited : v.exitEpoch = FAR_FUTURE_EPOCH) :
    w.exitEpoch = getCurrentEpoch pre ∧
      w.withdrawableEpoch =
        getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨-, -, -, exit, withdraw⟩ := each i v w before after
  rw [legacyValidatorExit_active unslashed notWithdrawn unexited] at exit withdraw
  simp only [legacy, ↓reduceIte] at exit withdraw
  exact ⟨exit, withdraw⟩

/-- A legacy validator with a queued exit exits no later than the upgrade epoch.

Its withdrawable epoch is the later of its old one and the new one. -/
theorem upgradeToIzar1880_dates_of_queued {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (legacy : IzarUpgrade.legacy v w = true)
    (unslashed : v.slashed = false) (notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch)
    (queued : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    w.exitEpoch = min v.exitEpoch (getCurrentEpoch pre) ∧
      w.withdrawableEpoch = max v.withdrawableEpoch
        (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨-, -, -, exit, withdraw⟩ := each i v w before after
  rw [legacyValidatorExit_queued unslashed notWithdrawn queued] at exit withdraw
  simp only [legacy, ↓reduceIte] at exit withdraw
  exact ⟨exit, withdraw⟩

/-! ## What leaves the active set -/

/-- **What leaves.** A validator active before the upgrade and not after is a legacy validator.

Both activity tests are at one epoch, from the upgrade epoch on.

It is unslashed, and its exit is at the upgrade epoch at the latest. -/
theorem upgradeToIzar1880_exited_legacy {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) {e : Epoch} (late : getCurrentEpoch pre ≤ e)
    (wasActive : isActiveValidator v e = true) (notActive : isActiveValidator w e = false) :
    IzarUpgrade.legacy v w = true ∧ v.slashed = false ∧
      w.exitEpoch = min v.exitEpoch (getCurrentEpoch pre) := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨-, -, activation, exit, -⟩ := each i v w before after
  have wasLive := wasActive
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at wasLive
  have lowers : w.exitEpoch ≤ e := by
    refine UInt64.not_lt.mp fun inside => ?_
    have active : isActiveValidator w e = true := by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, activation]
      exact ⟨wasLive.1, inside⟩
    rw [active] at notActive
    cases notActive
  -- Without a lowering the exit is the old one, and the validator would still be active.
  by_cases legacy : IzarUpgrade.legacy v w = true
  · by_cases unslashed : v.slashed = false
    · by_cases notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch
      · refine ⟨legacy, unslashed, ?_⟩
        by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
        · rw [(upgradeToIzar1880_dates_of_unexited ok before after legacy unslashed notWithdrawn
            far).1, far]
          have below := UInt64.le_of_lt (UInt64.lt_of_le_of_lt late (far ▸ wasLive.2))
          rw [UInt64.min_def]
          split
          · rename_i bound
            exact UInt64.le_antisymm below (by simpa using bound) ▸ rfl
          · rfl
        · exact (upgradeToIzar1880_dates_of_queued ok before after legacy unslashed notWithdrawn
            far).1
      · have withdrawn := UInt64.not_le.mp notWithdrawn
        have same := (upgradeToIzar1880_dates_of_retired ok before after (.inr withdrawn)).1
        exact absurd (same ▸ lowers) (UInt64.not_le.mpr wasLive.2)
    · have same := (upgradeToIzar1880_dates_of_retired ok before after
        (.inl (by simpa using unslashed))).1
      exact absurd (same ▸ lowers) (UInt64.not_le.mpr wasLive.2)
  · have notLegacy : IzarUpgrade.legacy v w = false := by simpa using legacy
    have same := (upgradeToIzar1880_dates_of_not_legacy ok before after notLegacy).2.2.1
    exact absurd (same ▸ lowers) (UInt64.not_le.mpr wasLive.2)

/-! ## The order of the new withdrawable epochs -/

/-- **A local pair theorem: the upgrade keeps the order of two queued legacy exits.**

It is not a theorem about the queue or the run.

Take two unslashed legacy validators with queued exits, not withdrawable before the upgrade.

They keep the order of their withdrawable epochs.

Both take the later of their own and `F + delay`, which is monotone. -/
theorem upgradeToIzar1880_queued_ordered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i j : Nat}
    {vi vj wi wj : Validator} (beforeI : pre.validators.data[i]? = some vi)
    (beforeJ : pre.validators.data[j]? = some vj)
    (afterI : post.validators.data[i]? = some wi) (afterJ : post.validators.data[j]? = some wj)
    (legacyI : IzarUpgrade.legacy vi wi = true) (legacyJ : IzarUpgrade.legacy vj wj = true)
    (unslashedI : vi.slashed = false) (unslashedJ : vj.slashed = false)
    (liveI : getCurrentEpoch pre ≤ vi.withdrawableEpoch)
    (liveJ : getCurrentEpoch pre ≤ vj.withdrawableEpoch)
    (queuedI : vi.exitEpoch ≠ FAR_FUTURE_EPOCH) (queuedJ : vj.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (ordered : vi.withdrawableEpoch ≤ vj.withdrawableEpoch) :
    wi.withdrawableEpoch ≤ wj.withdrawableEpoch := by
  rw [(upgradeToIzar1880_dates_of_queued ok beforeI afterI legacyI unslashedI liveI queuedI).2,
    (upgradeToIzar1880_dates_of_queued ok beforeJ afterJ legacyJ unslashedJ liveJ queuedJ).2]
  have toNatMax : ∀ a b : UInt64, (max a b).toNat = max a.toNat b.toNat := by
    intro a b
    rw [UInt64.max_def]
    split
    · rename_i le
      have := UInt64.le_iff_toNat_le.mp le
      omega
    · rename_i gt
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp gt)
      omega
  rw [UInt64.le_iff_toNat_le, toNatMax, toNatMax]
  have := UInt64.le_iff_toNat_le.mp ordered
  omega

end EthLib.Consensus
