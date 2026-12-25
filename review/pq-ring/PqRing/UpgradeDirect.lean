import PqRing.Keys
import EthLib.Consensus.Transition.UpgradeIzar
import EthLib.Consensus.Proofs.Transition.IzarValidators
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
import EthLib.Consensus.Proofs.Transition.LegacyDeposits
import EthLib.Consensus.Proofs.Transition.ForkBoundary

/-!
# The keys of the direct upgrade from Heze to Izar

The upgrade is `upgradeToIzar1880` (izar/fork.md, `upgrade_to_izar`, at consensus-specs 1880af939).

It replaces the two-step crossing of `PqRing.Upgrade`, which this file does not read.

`directKeyOf` is the key the upgrade gives an index of the Heze state.

It is the data of its last applied registration, or the pair derived from its BLS key.

`upgradeToIzar1880_keyOf` states that the upgraded state holds that key, at each Heze index.

`legacyAfter` reads which validators hold their own derived key after the upgrade.

`directLegacy` is the start of the legacy set of K0: those that also exited by the upgrade epoch.

A slashed legacy validator keeps its exit (izar/fork.md:279–281), so it may be outside it.

`upgradeToIzar1880_legacyExited` states K0's base on that set.
-/

namespace EthLib.Consensus.Ring

open Base

variable {preset : Preset} {config : Config}

/-- **The records after the upgrade.** Each validator holds the keys of its Izar record.

The exits write only dates, and the effective balance pass writes only effective balances. -/
theorem upgradeToIzar1880_records {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    -- The registry of the Heze state converts to `converted`.
    ∃ converted, upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
        LegacyKeccak.computeLegacyVrfRoot
        (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok converted ∧
      -- The upgrade keeps each index, and can add validators at the end.
      pre.validators.data.size ≤ post.validators.data.size ∧
      -- Each validator of the Heze registry has the keys of its converted record.
      ∀ (i : Nat) (v : IzarValidator) (w : Validator), converted[i]? = some v →
        post.validators.data[i]? = some w → w.xmssPubkey = v.pubkey ∧ w.vrfRoot = v.vrfRoot := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, converted, convertedOk, ⟨_, _, _⟩, -, first, firstOk, moved, movedOk, _, -,
    exited, exitedOk, applied, appliedOk, updated, updatedOk, sets, setsOk, _, -, _, -, rfl⟩ := ok
  have size := upgradeValidatorsToIzar_size convertedOk
  -- The registry starts as the converted records, and the consolidations move only balances.
  have firstEq : first.validators.data = converted.map IzarUpgrade.record := by
    unfold IzarUpgrade.initial at firstOk
    dsimp only at firstOk
    split at firstOk
    · cases firstOk
      rfl
    · cases firstOk
  have movedEq : moved.validators = first.validators := by
    simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
    obtain ⟨_, -, folded⟩ := movedOk
    refine foldlM_ok_invariant (fun s => s.validators = first.validators) ?_ rfl folded
    rintro s ⟨source, target⟩ t held step
    simp only [bind_ok_iff] at step
    obtain ⟨_, -, _, -, step⟩ := step
    split at step
    · exact (applyConsolidation_validators step).trans held
    · cases step
      exact held
  have records : moved.validators.data = converted.map IzarUpgrade.record := by
    rw [movedEq, firstEq]
  rw [records] at exitedOk
  simp only [initiateLegacyValidatorExits, bind_ok_iff] at exitedOk
  obtain ⟨_, -, exitedOk⟩ := exitedOk
  obtain ⟨exitedSize, exits⟩ := legacyValidatorExitsWith_ok_iff.mp exitedOk
  have setsEq : sets.validators.data = updated.validators.data := by
    rw [upgradeAttestingSets_frame setsOk]
  have updatedSize : updated.validators.data.size = applied.validators.data.size :=
    (sameSizes_processEffectiveBalanceUpdates updatedOk).1
  -- The leftover deposits keep every validator at its position, and may add some after them.
  have leftovers := IzarUpgrade.processLegacyDeposits_frame appliedOk
  have grown : exited.size ≤ applied.validators.data.size := leftovers.size_le
  refine ⟨converted, convertedOk, ?_, fun i v w found read => ?_⟩
  · change _ ≤ sets.validators.data.size
    rw [setsEq, updatedSize]
    rw [exitedSize, Array.size_map, size] at grown
    exact grown
  · -- The exits write only dates, and the last pass writes only effective balances.
    change sets.validators.data[i]? = some w at read
    rw [setsEq] at read
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    have bound : i < (converted.map IzarUpgrade.record).size := by simpa using inside
    have exitInside : i < exited.size := by omega
    have appliedEq : applied.validators.data[i]? = some (exited[i]'exitInside) :=
      (leftovers.getElem? exitInside).trans (Array.getElem?_eq_getElem exitInside)
    obtain ⟨_, _, _, _, -, written, -⟩ :=
      (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updatedOk).2 i
        (exited[i]'exitInside) appliedEq
    obtain rfl := Option.some.inj (read.symm.trans written)
    obtain ⟨old, -, notLegacy, isLegacy⟩ := exits i bound
    clear written
    generalize exited[i]'exitInside = e at notLegacy isLegacy ⊢
    rw [Array.getElem_map] at notLegacy isLegacy
    cases legacy : IzarUpgrade.legacy old (IzarUpgrade.record converted[i]) with
    | false =>
      obtain rfl := notLegacy legacy
      exact ⟨rfl, rfl⟩
    | true =>
      obtain rfl := isLegacy legacy
      unfold legacyValidatorExit
      repeat' split
      all_goals exact ⟨rfl, rfl⟩

/-- **The key the direct upgrade gives an index of the Heze state**, its XMSS key then its VRF root.

The finalized slot is read as the upgrade reads it; when it does not compute, there is none.

An index with an applied registration takes that registration's data.

Any other index takes the pair derived from its BLS key; past the registry there is none. -/
def directKeyOf (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Option PQData :=
  match computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch with
  | .error _ => none
  | .ok s => (pre.validators.data[i.toNat]?).map fun v =>
    match lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList none
        i.toNat with
    | some r => pqKey r.pqData ++ r.pqData.extract 40 80
    | none => LegacyKeccak.computeLegacyXmssPubkey v.pubkey.bytes ++
        LegacyKeccak.computeLegacyVrfRoot v.pubkey.bytes

/-- **U4.2 on the direct upgrade.** After it, each Heze index holds the key of `directKeyOf`.

The upgrade appends a validator for each leftover deposit of an unknown key.

Those indices are past the Heze registry, where `directKeyOf` gives none, so they are left out. -/
theorem upgradeToIzar1880_keyOf {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    (i : ValidatorIndex) (registry : i.toNat < pre.validators.data.size) :
    keyOf post i = directKeyOf pre i := by
  obtain ⟨converted, convertedOk, size, keys⟩ := upgradeToIzar1880_records ok
  obtain ⟨s, slot, each⟩ := upgradeValidatorsToIzar_getElem? convertedOk
  unfold keyOf directKeyOf
  rw [slot]
  dsimp only
  cases found : pre.validators.data[i.toNat]? with
  | none => exact absurd (Array.getElem?_eq_none_iff.mp found) (Nat.not_le.mpr registry)
  | some v =>
    have inside : i.toNat < post.validators.data.size := Nat.lt_of_lt_of_le registry size
    have record := each i.toNat
    rw [found, Option.map_some] at record
    obtain ⟨xmss, vrf⟩ := keys i.toNat _ _ record (Array.getElem?_eq_getElem inside)
    rw [Array.getElem?_eq_getElem inside, Option.map_some, Option.map_some, xmss, vrf]
    -- The record of an applied registration holds its data, and any other the derived pair.
    cases lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList none
        i.toNat <;> rfl

/-! ## The legacy set of the direct upgrade -/

/-- Validator `i` holds its own derived key after the upgrade, whatever its exit. -/
def legacyAfter (pre : BeaconState preset .hegota) (post : BeaconState preset .pq)
    (i : ValidatorIndex) : Prop :=
  ∃ v w, pre.validators.data[i.toNat]? = some v ∧ post.validators.data[i.toNat]? = some w ∧
    IzarUpgrade.legacy v w = true

/-- `L₀` of the direct upgrade: legacy after it, and exited by the upgrade epoch. -/
def directLegacy (pre : BeaconState preset .hegota) (post : BeaconState preset .pq)
    (i : ValidatorIndex) : Prop :=
  ∃ v w, pre.validators.data[i.toNat]? = some v ∧ post.validators.data[i.toNat]? = some w ∧
    IzarUpgrade.legacy v w = true ∧ w.exitEpoch ≤ getCurrentEpoch pre

/-- A validator of `directLegacy` holds its own derived key. -/
theorem legacyAfter_of_directLegacy {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} {i : ValidatorIndex} (legacy : directLegacy pre post i) :
    legacyAfter pre post i := by
  obtain ⟨v, w, before, after, derived, -⟩ := legacy
  exact ⟨v, w, before, after, derived⟩

/-- **The base of K0 on the direct upgrade.** Each index of `directLegacy` has exited by `F`.

`F` is the upgrade epoch, and the upgrade keeps the slot, so the state is at `F` too.

It needs no fact about `pre`: the exit bound is in the definition of the set. -/
theorem upgradeToIzar1880_legacyExited {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    LegacyExited (directLegacy pre post) (getCurrentEpoch pre) post := by
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, (upgradeFrame_upgradeToIzar1880 ok).slot]
  intro i legacy
  obtain ⟨v, w, -, after, -, exited⟩ := legacy
  refine ⟨(Array.getElem?_eq_some_iff.mp after).1, fun u read => ?_⟩
  obtain rfl := Option.some.inj (read.symm.trans after)
  have le := UInt64.le_iff_toNat_le.mp exited
  rw [epoch]
  exact ⟨le, .inr (.inr le)⟩

#print axioms upgradeToIzar1880_records
#print axioms upgradeToIzar1880_keyOf
#print axioms legacyAfter_of_directLegacy
#print axioms upgradeToIzar1880_legacyExited

end EthLib.Consensus.Ring
