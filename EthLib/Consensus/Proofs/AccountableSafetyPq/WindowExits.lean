module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.DriftBoundPq

/-!
# The exits that land in a window from PQ

The membership law prices each key at its least held price on a tail, `minWeight`.

A key held at any state of a tail is priced at most at its effective balance there.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A key that a tail prices keeps a price, at most that one, on any longer tail. -/
theorem minWeight_append_le {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (rest : Run config checks m y) {k : BLSPubkey} {w : Nat} (priced : minWeight pre k = some w) :
    ∃ w', minWeight (pre.append rest) k = some w' ∧ w' ≤ w := by
  induction rest with
  | nil => exact ⟨w, priced, le_rfl⟩
  | snoc rest step ih =>
    obtain ⟨w', eq, le⟩ := ih
    show ∃ w'', minWeight ((pre.append rest).snoc step) k = some w'' ∧ w'' ≤ w
    simp only [minWeight, eq]
    split
    · exact ⟨_, rfl, (min_le_left _ _).trans le⟩
    · exact ⟨w', rfl, le⟩

/-- A key that a tail's state `m` holds is priced at most at its effective balance at `m`.

The tail may go on past `m`. -/
theorem minWeight_le_of_held {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (rest : Run config checks m y) {k : BLSPubkey} (held : k ∈ heldRefKeys m.state) :
    (minWeight (pre.append rest) k).getD 0 ≤ effectiveWeight m.state k := by
  -- The tail up to `m` prices the key at most at its balance at `m`.
  obtain ⟨w, priced, le⟩ : ∃ w, minWeight pre k = some w ∧ w ≤ effectiveWeight m.state k := by
    cases pre with
    | nil => exact ⟨_, by simp [minWeight, held], le_rfl⟩
    | snoc pre step =>
      simp only [minWeight, held, ite_true]
      cases minWeight pre k <;> simp
  obtain ⟨w', eq, le'⟩ := minWeight_append_le pre rest priced
  rw [eq, Option.getD_some]
  exact le'.trans le

/-- **The exits booked from a PQ state `x` that land by a tail's end fit the window's churns.**

Take validators with no exit at `x`, each with one at the end `u` of a tail from `x`.

Each lands after the epoch of `x` plus the seed lookahead, and by the epoch of `u`.

Their booked prices fit two PQ caps and an exit and a consolidation churn per epoch past that.

Each price is a departure charge of the tail: the effective balance before the booking step.

It is `Run.pinPostBookings_le` under the membership law's premise on the upgrade's carries. -/
theorem Run.windowBookings_le {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (upgrade : PinUpgradeCarries config checks g)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Finset ValidatorIndex)
    (fresh : ∀ v ∈ post, ∃ old w, x.validators.data[v.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ u.validators.data[v.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch u).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      Models.stake booked post ≤ 2 * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat +
        ((getCurrentEpoch u).toNat -
            ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          (pinExitChurn config preset + pinConsolidationChurn config preset) :=
  Run.pinPostBookings_le genesis caps order fits
    (PinInheritedCarries.of_upgrade genesis caps order fits upgrade) pq shared tail post fresh

end EthLib.Consensus.DirectSafety
