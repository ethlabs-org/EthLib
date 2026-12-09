import PqRing.Model
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.ForkBoundary

/-!
# The FFG boundary link at F − 1: no PQ vote counts toward an epoch before the fork

Statement row "FFG boundary" of `review/pq-ring/statements.md` (sketch :82, :120–121; #13 r454).

`getAttestingSet` is empty before the fork epoch, so no validator attests at an epoch before it.

The upgrade's ring keeps the upgraded beacon state, so this holds right after the upgrade.

The PQ step at the end of F weighs F − 1 by a total balance of the empty set, one increment.

So, when the total of F exceeds one and a half increments, it adds no justification of F − 1.

Bit 1 after it is bit 0 before it, carried from bit 0 of the Heze state before the upgrade.

EthLib's justification still reads the record-based active set, not the ring.

So `processJustification_previous_of_ring` takes, as premises, that its reads equal the ring's.

They become lemmas when the model is translated from the ring spec branch.

The empty ring slots of F + 2 and F + 3 at the upgrade are L8's U3; nothing here reads them.

PQ's current-epoch arm may still justify F, and with the inherited bit 1 finalize F − 1.

Nothing here rules that out.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-- Before the fork epoch the attesting set is empty. -/
theorem getAttestingSet_of_lt_fork (s : RingState preset) {epoch : Epoch}
    (before : epoch < s.beacon.forkVersions.epoch) :
    getAttestingSet s epoch = .ok (.empty epoch) := by
  simp [getAttestingSet, before]; rfl

/-- Before the fork epoch no validator attests. -/
theorem getActiveValidatorIndices_of_lt_fork (s : RingState preset) {epoch : Epoch}
    (before : epoch < s.beacon.forkVersions.epoch) :
    getActiveValidatorIndices s epoch = .ok [] := by
  simp [getActiveValidatorIndices, getAttestingSet_of_lt_fork s before, AttestingSet.empty]

/-- The upgrade's ring wraps the upgraded beacon state unchanged. -/
theorem upgradeAttestingSets_beacon {config : Config} {rc : RingConfig}
    {post : BeaconState preset .pq} {s : RingState preset}
    (upgraded : upgradeAttestingSets config rc post = .ok s) : s.beacon = post := by
  -- Each epoch's set is written into the ring, which keeps the beacon state.
  have kept : ∀ (epochs : List Epoch) (start t : RingState preset),
      epochs.foldlM (fun s nextEpoch => do
        return s.withSet nextEpoch (← computeUpgradeAttestingSet config rc s nextEpoch)) start =
        .ok t → t.beacon = start.beacon := by
    intro epochs
    induction epochs with
    | nil =>
      intro start t folded
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at folded
      rw [folded]
    | cons epoch rest ih =>
      intro start t folded
      simp only [List.foldlM_cons, bind_ok_iff, pure, Except.pure] at folded
      obtain ⟨_, ⟨_, -, written⟩, folded⟩ := folded
      rw [Except.ok.injEq] at written
      rw [ih _ _ folded, ← written]
      rfl
  simp only [upgradeAttestingSets, bind_ok_iff] at upgraded
  obtain ⟨_, -, folded⟩ := upgraded
  exact kept _ _ _ folded

/-- After the upgrade no validator attests at an epoch before the fork. -/
theorem upgradeAttestingSets_before_fork {config : Config} {rc : RingConfig}
    {post : BeaconState preset .pq} {s : RingState preset}
    (upgraded : upgradeAttestingSets config rc post = .ok s) {epoch : Epoch}
    (before : epoch < post.forkVersions.epoch) :
    getActiveValidatorIndices s epoch = .ok [] := by
  apply getActiveValidatorIndices_of_lt_fork
  rw [upgradeAttestingSets_beacon upgraded]
  exact before

/-- A step that weighs the previous epoch below two thirds adds no justification of it.

Bit 1 of the result is bit 0 of the state.

The current justified checkpoint is the old one or one of the current epoch. -/
theorem weighJustificationAndFinalization_previous_of_lt {fork : Base.Fork}
    {state after : BeaconState preset fork} {total previousTarget currentTarget : Gwei}
    (weighed : weighJustificationAndFinalization state total previousTarget currentTarget =
      .ok after)
    (below : 3 * previousTarget.toNat < 2 * total.toNat) :
    after.justificationBits.bits[1] = state.justificationBits.bits[0] ∧
      (after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∨
        after.currentJustifiedCheckpoint.epoch = getCurrentEpoch state) := by
  -- The previous epoch fails its test, read through the checked products.
  have fails : ∀ threshold weight : Gwei, mulChecked total 2 = .ok threshold →
      mulChecked previousTarget 3 = .ok weight → ¬ threshold ≤ weight := by
    intro threshold weight thresholdOk weightOk le
    have := (mulChecked_ok_iff.mp thresholdOk).2
    have := (mulChecked_ok_iff.mp weightOk).2
    simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat] at *
    omega
  refine ⟨?_, ?_⟩
  · have computed := weighed
    simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨previousWeight, previousOk, threshold, thresholdOk, first, firstOk, currentWeight,
      currentOk, second, secondOk, _, _, _, _, _, _, _, _, rfl⟩ := computed
    have := fails threshold previousWeight thresholdOk previousOk
    simp [shiftJustificationBits, this]
  · rcases weighJustificationAndFinalization_currentJustified weighed with ⟨same, -⟩ |
      ⟨current, threshold, weight, thresholdOk, weightOk, passed, epoch, -⟩
    · exact .inl same
    · cases current
      · exact absurd passed (fails threshold weight thresholdOk weightOk)
      · exact .inr epoch

/-- The total balance of no validator is one increment. -/
theorem getTotalBalance_nil {fork : Base.Fork} (state : BeaconState preset fork) :
    getTotalBalance state [] = .ok preset.EFFECTIVE_BALANCE_INCREMENT := by
  have zero : sumMarked state.validators.data
      (Array.replicate state.validators.data.size false) = 0 := by
    rw [sumMarked_eq_sum]
    simp only [Array.getElem?_replicate]
    rw [List.map_congr_left (g := fun _ => 0) fun j _ => by split <;> simp_all]
    induction List.range state.validators.data.size with
    | nil => rfl
    | cons _ _ ih => simp
  have top : max preset.EFFECTIVE_BALANCE_INCREMENT 0 = preset.EFFECTIVE_BALANCE_INCREMENT := by
    rw [UInt64.max_def]
    split
    · rename_i h
      exact (UInt64.le_antisymm h UInt64.zero_le).symm
    · rfl
  unfold getTotalBalance markIndices
  simp only [List.find?_nil, List.foldl_nil, zero]
  simp [top]
  rfl

/-- The PQ step at the end of the fork epoch adds no justification of the epoch before it.

The step must run, so the epoch is past 1, the genesis no-op.

Its reads of the previous epoch's participants and of the total balance must be the ring's.

The ring's total must exceed one and a half increments. -/
theorem processJustification_previous_of_ring {s : RingState preset}
    {after : BeaconState preset .pq}
    (computed : processJustificationAndFinalizationAltair s.beacon (by decide) = .ok after)
    (late : 1 < (getCurrentEpoch s.beacon).toNat)
    (before : getPreviousEpoch s.beacon < s.beacon.forkVersions.epoch)
    (participants : ∀ previous, getUnslashedParticipatingIndices s.beacon (by decide)
        TIMELY_TARGET_FLAG_INDEX (getPreviousEpoch s.beacon) = .ok previous →
      ∀ active, getActiveValidatorIndices s (getPreviousEpoch s.beacon) = .ok active →
        ∀ index ∈ previous, index ∈ active)
    (totalRead : ∀ total, EthLib.Consensus.getTotalActiveBalance s.beacon = .ok total →
      Ring.getTotalActiveBalance s = .ok total)
    (core : ∀ total, Ring.getTotalActiveBalance s = .ok total →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) :
    after.justificationBits.bits[1] = s.beacon.justificationBits.bits[0] ∧
      (after.currentJustifiedCheckpoint = s.beacon.currentJustifiedCheckpoint ∨
        after.currentJustifiedCheckpoint.epoch = getCurrentEpoch s.beacon) := by
  have notGenesis : ¬ getCurrentEpoch s.beacon ≤ GENESIS_EPOCH + 1 := by
    rw [UInt64.le_iff_toNat_le]
    have : (GENESIS_EPOCH + 1 : Epoch).toNat = 1 := by decide
    omega
  simp only [processJustificationAndFinalizationAltair, notGenesis, ↓reduceIte, bind_ok_iff,
    liftAccessor_ok] at computed
  obtain ⟨previous, previousOk, current, -, total, totalOk, previousBalance, balanceOk,
    currentBalance, -, weighed⟩ := computed
  -- No validator attests at the previous epoch, so no participant counts.
  have empty : previous = [] := by
    have none := participants previous previousOk [] (getActiveValidatorIndices_of_lt_fork s before)
    cases previous with
    | nil => rfl
    | cons index _ => exact absurd (none index (by simp)) (by simp)
  subst empty
  rw [getTotalBalance_nil, Except.ok.injEq] at balanceOk
  subst balanceOk
  exact weighJustificationAndFinalization_previous_of_lt weighed
    (core total (totalRead total totalOk))

/-- The upgrade to PQ carries Heze's bits of justification. -/
theorem upgradeToPq_justificationBits {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok post) :
    post.justificationBits = pre.justificationBits := by
  have next : upgradeNext config SignatureChecks.acceptAll ⟨.hegota, pre⟩ =
      .ok ⟨⟨.pq, post⟩, (by decide : Fork.hegota < .pq)⟩ := by
    simp [upgradeNext, upgraded]
  exact (upgradeFrame_upgradeNext next).justificationBits

/-- After the PQ step at the end of F, the bit of F − 1 is bit 0 of the Heze state.

That is the state before the upgrade; this does not show that Heze's step set the bit.

The upgrade copies Heze's bits.

`carried`, an unchained premise, asks that bit 0 at the step is bit 0 after the upgrade.

It is not chained over the slots of F here.

The other premises are those of `processJustification_previous_of_ring`. -/
theorem processJustification_previous_of_heze {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq} {s : RingState preset}
    {after : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok post)
    (carried : s.beacon.justificationBits.bits[0] = post.justificationBits.bits[0])
    (computed : processJustificationAndFinalizationAltair s.beacon (by decide) = .ok after)
    (late : 1 < (getCurrentEpoch s.beacon).toNat)
    (before : getPreviousEpoch s.beacon < s.beacon.forkVersions.epoch)
    (participants : ∀ previous, getUnslashedParticipatingIndices s.beacon (by decide)
        TIMELY_TARGET_FLAG_INDEX (getPreviousEpoch s.beacon) = .ok previous →
      ∀ active, getActiveValidatorIndices s (getPreviousEpoch s.beacon) = .ok active →
        ∀ index ∈ previous, index ∈ active)
    (totalRead : ∀ total, EthLib.Consensus.getTotalActiveBalance s.beacon = .ok total →
      Ring.getTotalActiveBalance s = .ok total)
    (core : ∀ total, Ring.getTotalActiveBalance s = .ok total →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 * total.toNat) :
    after.justificationBits.bits[1] = pre.justificationBits.bits[0] := by
  rw [(processJustification_previous_of_ring computed late before participants totalRead
    core).1, carried, upgradeToPq_justificationBits upgraded]

end EthLib.Consensus.Ring
