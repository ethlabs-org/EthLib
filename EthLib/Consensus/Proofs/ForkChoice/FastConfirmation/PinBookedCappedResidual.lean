module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBookedResidual

/-!
# What a booked source can move beyond its booked price, within its cap

`pinInflowMass` is capped by the source's withdrawal cap at `fin`.

So the residual over the booked price is at most that cap less the price.

The excess of the actual balance counts only up to the cap.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **From PQ, a booked source's residual over its price is bounded within its cap.**

`cap` is the withdrawal cap that `pinInflowMass` reads at `fin`, and `actual` the actual balance.

The residual is at most `cap − booked`, and at most the end rises plus the capped actual excess. -/
theorem _root_.EthLib.Consensus.Run.pinInflowMass_sub_booked_le_capped
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) :
    (∀ v ∈ S, pinInflowMass fin v.toNat - booked v ≤
      min ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) - booked v)
        (run.keyEndRise v.toNat +
          min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) - balanceAt fin v.toNat)
            ((((fin.validators.data[v.toNat]?).map fun w =>
                (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
              balanceAt fin v.toNat))) ∧
    ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v) ≤
      ∑ v ∈ S, min ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) - booked v)
        (run.keyEndRise v.toNat +
          min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) - balanceAt fin v.toNat)
            ((((fin.validators.data[v.toNat]?).map fun w =>
                (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
              balanceAt fin v.toNat)) := by
  have each : ∀ v ∈ S, pinInflowMass fin v.toNat - booked v ≤
      min ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) - booked v)
        (run.keyEndRise v.toNat +
          min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) - balanceAt fin v.toNat)
            ((((fin.validators.data[v.toNat]?).map fun w =>
                (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
              balanceAt fin v.toNat)) := by
    intro v member
    obtain ⟨charge, chargeMember, index, amount⟩ := charged v member
    -- The effective balance at `fin` exceeds the price by at most the end rises (PR 319).
    have rise := run.effectiveAt_sub_charge_le_keyEndRise pq charge chargeMember
    rw [index, amount] at rise
    have same : effectiveAt ⟨fork, fin⟩ v.toNat = balanceAt fin v.toNat := rfl
    rw [same] at rise
    -- The mass is the larger of the two balances, capped.
    have mass : pinInflowMass fin v.toNat = min (max (balanceAt fin v.toNat)
        (((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0))
        (((fin.validators.data[v.toNat]?).map fun w =>
          (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) := rfl
    rw [mass]
    omega
  exact ⟨each, Finset.sum_le_sum each⟩

end EthLib.Consensus.Models.Network
