import PqRing.AccountableSafety
import PqRing.Upgrade

/-!
# A3 across the two-step upgrade, kept as the historical record

This historical record of A3 over two upgrades, like `PqRing.Upgrade`, does not build on this base.

`accountable_safety_from_upgradeDirect` in `PqRing.AccountableSafetyDirect` replaces it.
-/

namespace EthLib.Consensus.Ring.AccountableSafety

open Base Uint64 BigOperators

variable {preset : Preset} {config : Config}

/-- **A3 from the upgrade**, the form readers take: both branches run from the upgrade output.

The legacy set at `X = r.beacon` is `L₀ = upgradeLegacy (removeUnfinalizedPqRegistrations pre)`.

It is read on the filtered Heze state, as the upgrade reads it.

The ring upgrades `pre` to Izar and then to PQ, as the spec does.

`upgradeToPqRing_exited` discharges `LegacyExited` at the upgrade epoch `F = getCurrentEpoch pre`.

`late` and `inX` are A3's, read at `X = r.beacon`. -/
theorem accountable_safety_from_upgrade {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r s₁ s₂ : RingState preset}
    {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ} {L₁ L₂ : ValidatorIndex → Prop}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid)
    (ok : upgradeToPqRing config rc mid = .ok r)
    (branch₁ : KChain r.beacon s₁.beacon (upgradeLegacy (removeUnfinalizedPqRegistrations pre)) L₁)
    (branch₂ : KChain r.beacon s₂.beacon (upgradeLegacy (removeUnfinalizedPqRegistrations pre)) L₂)
    (late : (getCurrentEpoch pre).toNat ≤ e₁.toNat)
    (inX : ∀ i ∈ f₁.signers ∩ f₂.signers, i.toNat < r.beacon.validators.data.size)
    (conflict : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i)) :
    (∀ i ∈ f₁.signers ∩ f₂.signers, keyOf s₁.beacon i = keyOf s₂.beacon i ∧
      keyOf s₁.beacon i = keyOf r.beacon i ∧ ((keyOf r.beacon i).isSome ∧ ¬ L₁ i ∧ ¬ L₂ i) ∧
      SlashablePair (f₁.vote i) (f₂.vote i)) ∧
    (∑ i ∈ f₁.stake, w i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, w i) +
      2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) + (∑ i ∈ f₂.stake \ f₁.stake, w i) :=
  accountable_safety f₁ f₂ branch₁ branch₂ (upgradeToPqRing_exited izar ok) late inX conflict

end EthLib.Consensus.Ring.AccountableSafety
