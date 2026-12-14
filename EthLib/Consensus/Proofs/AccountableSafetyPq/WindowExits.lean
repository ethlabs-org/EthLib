module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.DriftBoundPq

/-!
# The exits that land in a window from PQ

The membership law prices each key at its least held price on a tail, `minWeight`.

A key held at any state of a tail is priced at most at its effective balance there.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 Cryptography.Bls Models.Network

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

/-- A validator that an update admits to the core has no exit at the update's input.

The update at epoch `E` reads the core of `E + 1` and writes that of `E + 2`. -/
theorem updateEntrant_unexited (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {fork : Fork} {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config update pq = .ok after) :
    ∀ v ∈ updateWritten config pq update \ updateRead pq update, ∃ validator,
      update.validators.data[v.toNat]? = some validator ∧
        validator.exitEpoch = FAR_FUTURE_EPOCH := by
  have writtenEq : updateWritten config pq update =
      heldCore pq after (getCurrentEpoch update + 2) := by
    unfold updateWritten
    rw [computed]
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  obtain ⟨previousEpoch, previous, previousEpochOk, previousOk, entered⟩ :=
    computeCoreIndicesFrom_entrant_unexited coreOk
  -- The epoch written is the current one plus two, and the one read is one before it.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have previousEq := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp previousEpochOk)).2
  simp only [UInt64.toNat_one] at previousEq
  have fits : (getCurrentEpoch update).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  have epochIs : epoch = getCurrentEpoch update + 2 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega)
  have previousIs : previousEpoch = getCurrentEpoch update + 1 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega)
  subst epochIs previousIs
  -- The written set holds the new core, and the update reads the previous one.
  have coreEq : written.core.data.toList = core := by
    unfold computeAttestingSet at writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, storedOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    exact toAttestingSetIndices_ok storedOk
  have read : getAttestingSet { { update with coreEntryBalance := fun _ => kept } with
      attestingSets := fun _ => ring } pq (getCurrentEpoch update + 2) = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  have readSet : updateRead pq update = previous.core.data.toList.toFinset :=
    heldCore_of_ok previousOk
  intro v member
  rw [writtenEq, heldCore_of_ok read, coreEq, readSet] at member
  obtain ⟨inCore, outside⟩ := Finset.mem_sdiff.mp member
  rcases entered v (List.mem_toFinset.mp inCore) with inPrevious | unexited
  · exact absurd (List.mem_toFinset.mpr inPrevious) outside
  · exact unexited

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
