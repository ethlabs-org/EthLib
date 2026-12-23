import PqRing.AccountableSafety
import PqRing.UpgradeDirect
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.UpgradeExitsPq
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder

/-!
# A3 on the direct upgrade from Heze to Izar

The upgrade is `upgradeToIzar1880` (izar/fork.md, `upgrade_to_izar`, at consensus-specs 1880af939).

It replaces the two-step crossing that `accountable_safety_from_upgrade` reads.

Both branches run from the upgrade output `X`, and `L₀` is `directLegacy`.

`upgradeToIzar1880_legacyExited` discharges K0's base at the upgrade epoch `F`.

The conclusion is A3's, with one more fact on each common signer.

It does not hold its own derived key after the upgrade (`legacyAfter`).

A slashed signer is excluded by slashing persistence: a certificate's signers are unslashed.

An unslashed legacy validator exits by `F`, so it is in `directLegacy` and off the first branch.

That last step needs `ExitsOrdered pre` for a validator already withdrawable before `F`.

`accountable_safety_from_upgradeDirect_of_runs` discharges the three premises with EthLib runs.
-/

namespace EthLib.Consensus.Ring.AccountableSafety

open Base Uint64 BigOperators

variable {preset : Preset}

/-- **A3 from the direct upgrade.** Both branches run from `x`, the upgrade output.

Each common signer is A3's, and it does not hold its own derived key after the upgrade.

The stake bound is A3's.

`persist₁` and `_persist₂` keep a signer that is slashed at `x` slashed at each end state.

The proof reads only `persist₁`; `_persist₂` keeps the statement symmetric.

`ordered` covers a validator the upgrade leaves with its dates because it was withdrawable early.

Unordered, an unslashed validator withdrawable at F − 1 that exits at F + 10 stays active, legacy.
-/
theorem accountable_safety_from_upgradeDirect {config : Config}
    {pre : BeaconState preset .hegota} {x : BeaconState preset .pq} {s₁ s₂ : RingState preset}
    {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ} {L₁ L₂ : ValidatorIndex → Prop}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    (ok : upgradeToIzar1880 config pre = .ok x)
    -- No validator of `pre` can withdraw before it exits.
    (ordered : ExitsOrdered pre)
    (branch₁ : KChain x s₁.beacon (directLegacy pre x) L₁)
    (branch₂ : KChain x s₂.beacon (directLegacy pre x) L₂)
    -- A validator slashed at `x` is still slashed at each end state.
    (persist₁ : SlashedPersistence x s₁.beacon) (_persist₂ : SlashedPersistence x s₂.beacon)
    (late : (getCurrentEpoch pre).toNat ≤ e₁.toNat)
    (inX : ∀ i ∈ f₁.signers ∩ f₂.signers, i.toNat < x.validators.data.size)
    (conflict : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i)) :
    (∀ i ∈ f₁.signers ∩ f₂.signers, keyOf s₁.beacon i = keyOf s₂.beacon i ∧
      keyOf s₁.beacon i = keyOf x i ∧
      ((keyOf x i).isSome ∧ ¬ L₁ i ∧ ¬ L₂ i ∧ ¬ legacyAfter pre x i) ∧
      SlashablePair (f₁.vote i) (f₂.vote i)) ∧
    (∑ i ∈ f₁.stake, w i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, w i) +
      2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) + (∑ i ∈ f₂.stake \ f₁.stake, w i) := by
  obtain ⟨keys, bound⟩ := accountable_safety f₁ f₂ branch₁ branch₂
    (upgradeToIzar1880_legacyExited ok) late inX conflict
  refine ⟨fun i member => ?_, bound⟩
  obtain ⟨one, two, ⟨some, notL₁, notL₂⟩, pair⟩ := keys i member
  refine ⟨one, two, ⟨some, notL₁, notL₂, ?_⟩, pair⟩
  rintro ⟨v, u, before, after, derived⟩
  obtain ⟨signer, found, -, unslashed⟩ := f₁.candidate i (Finset.mem_inter.mp member).1
  obtain ⟨kept, -⟩ := (upgradeToIzar1880_validators ok).2.2 i.toNat v u before after
  cases slashed : v.slashed
  · -- Unslashed, it exits by the upgrade epoch: it is in `directLegacy`, off the first branch.
    have exit : u.exitEpoch ≤ getCurrentEpoch pre := by
      by_cases notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch
      · by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
        · exact UInt64.le_of_eq (upgradeToIzar1880_dates_of_unexited ok before after derived
            slashed notWithdrawn far).1
        · rw [(upgradeToIzar1880_dates_of_queued ok before after derived slashed notWithdrawn
            far).1]
          exact Std.min_le_right
      · -- It keeps its dates, and its exit is no later than its early withdrawable epoch.
        have withdrawn := UInt64.not_le.mp notWithdrawn
        rw [(upgradeToIzar1880_dates_of_retired ok before after (.inr withdrawn)).1]
        exact UInt64.le_trans (ordered v (Array.mem_of_getElem? before))
          (UInt64.le_of_lt withdrawn)
    exact notL₁ ((branch₁.legacy_lt_size_iff (inX i member)).mpr
      ⟨v, u, before, after, derived, exit⟩)
  · -- Slashed, it stays slashed on the first branch, where every signer is unslashed.
    obtain ⟨t, read, flag⟩ := persist₁ i.toNat u after (kept.trans slashed)
    have same := Option.some.inj (found.symm.trans read)
    subst same
    exact absurd (unslashed.symm.trans flag) Bool.false_ne_true

/-- **A3 from the direct upgrade, over EthLib runs.**

The conclusion is that of `accountable_safety_from_upgradeDirect`.

`history` runs from genesis to `pre`, and `Run.exitWithdrawableOrder` gives `ExitsOrdered pre`.

`run₁` and `run₂` run from `x` to each end state, and `Run.slashedPersistence` keeps slashings.
-/
theorem accountable_safety_from_upgradeDirect_of_runs {config : Config}
    {checks : SignatureChecks} {g : ForkedBeaconState preset}
    {pre : BeaconState preset .hegota} {x : BeaconState preset .pq} {s₁ s₂ : RingState preset}
    {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ} {L₁ L₂ : ValidatorIndex → Prop}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    (ok : upgradeToIzar1880 config pre = .ok x)
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.hegota, pre⟩)
    (branch₁ : KChain x s₁.beacon (directLegacy pre x) L₁)
    (branch₂ : KChain x s₂.beacon (directLegacy pre x) L₂)
    (run₁ : Run config checks ⟨.pq, x⟩ ⟨.pq, s₁.beacon⟩)
    (run₂ : Run config checks ⟨.pq, x⟩ ⟨.pq, s₂.beacon⟩)
    (late : (getCurrentEpoch pre).toNat ≤ e₁.toNat)
    (inX : ∀ i ∈ f₁.signers ∩ f₂.signers, i.toNat < x.validators.data.size)
    (conflict : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i)) :
    (∀ i ∈ f₁.signers ∩ f₂.signers, keyOf s₁.beacon i = keyOf s₂.beacon i ∧
      keyOf s₁.beacon i = keyOf x i ∧
      ((keyOf x i).isSome ∧ ¬ L₁ i ∧ ¬ L₂ i ∧ ¬ legacyAfter pre x i) ∧
      SlashablePair (f₁.vote i) (f₂.vote i)) ∧
    (∑ i ∈ f₁.stake, w i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, w i) +
      2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) + (∑ i ∈ f₂.stake \ f₁.stake, w i) :=
  accountable_safety_from_upgradeDirect f₁ f₂ ok (Run.exitWithdrawableOrder history genesis)
    branch₁ branch₂ run₁.slashedPersistence run₂.slashedPersistence late inX conflict

#print axioms accountable_safety_from_upgradeDirect
#print axioms accountable_safety_from_upgradeDirect_of_runs

end EthLib.Consensus.Ring.AccountableSafety
