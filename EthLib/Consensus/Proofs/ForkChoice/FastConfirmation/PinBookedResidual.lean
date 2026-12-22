module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyPath
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinConsolidationInflow

/-!
# What a booked source can move beyond its booked price

A booked key's price is its effective balance before the step that charges it.

From PQ, its effective balance at the run's end exceeds that price by at most its end rises.

So `pinInflowMass` exceeds the price by at most those rises and the actual balance's excess.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **From PQ, a charged key's effective balance at a run's end exceeds its charge by its rises.**

The charge is the key's effective balance before its step, so the part from there covers the gap.

That part includes the charging step itself, and its end rises are at most the whole run's. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_sub_charge_le_keyEndRise
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (charge : DepartureCharge) (member : charge ∈ run.departureCharges) :
    effectiveAt y charge.index - charge.amount ≤ run.keyEndRise charge.index := by
  induction run with
  | nil => simp [Run.departureCharges] at member
  | @snoc middle last pre step ih =>
    have middlePq : .pq ≤ middle.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    -- The last step moves the key by at most its end rise there.
    have stepRise := (Run.nil.snoc step).effectiveAt_sub_le_keyEndRise middlePq charge.index
    simp only [Run.keyEndRise, Nat.zero_add] at stepRise
    simp only [Run.keyEndRise]
    rcases List.mem_append.mp member with earlier | latest
    · have before := ih earlier
      omega
    · -- The step charges the key at its effective balance at the step's input.
      obtain ⟨⟨old, i⟩, present, added⟩ := List.mem_filterMap.mp latest
      dsimp only at added
      split at added
      · cases added
      · split at added
        · cases Option.some.inj added
          have found : middle.state.validators.data[i]? = some old := by
            simpa only [Array.getElem?_toList] using List.mem_zipIdx_iff_getElem?.mp present
          have price : effectiveAt middle i = old.effectiveBalance.toNat := by
            simp [effectiveAt, found]
          dsimp only at stepRise ⊢
          omega
        · cases added

/-- **From PQ, a booked source moves at most its price, its end rises and its actual excess.**

`pinInflowMass` reads the larger of the effective and actual balances at `fin`, capped.

The source may be appended after `split`; the charge still reads its balance before its step. -/
theorem _root_.EthLib.Consensus.Run.pinInflowMass_sub_booked_le
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) :
    (∀ v ∈ S, pinInflowMass fin v.toNat - booked v ≤
      run.keyEndRise v.toNat +
        ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) - balanceAt fin v.toNat)) ∧
    ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v) ≤
      ∑ v ∈ S, (run.keyEndRise v.toNat +
        ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) - balanceAt fin v.toNat)) := by
  have each : ∀ v ∈ S, pinInflowMass fin v.toNat - booked v ≤
      run.keyEndRise v.toNat +
        ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) - balanceAt fin v.toNat) := by
    intro v member
    obtain ⟨charge, chargeMember, index, amount⟩ := charged v member
    have rise := run.effectiveAt_sub_charge_le_keyEndRise pq charge chargeMember
    rw [index, amount] at rise
    -- `balanceAt` and `effectiveAt` read the same effective balance.
    have same : effectiveAt ⟨fork, fin⟩ v.toNat = balanceAt fin v.toNat := rfl
    have mass : pinInflowMass fin v.toNat ≤ max (balanceAt fin v.toNat)
        (((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) := by
      unfold pinInflowMass
      exact min_le_left _ _
    omega
  exact ⟨each, Finset.sum_le_sum each⟩

end EthLib.Consensus.Models.Network
