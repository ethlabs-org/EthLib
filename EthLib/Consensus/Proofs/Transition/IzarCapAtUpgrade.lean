module

public import EthLib.Consensus.Transition.UpgradeIzar
public import EthLib.Consensus.Proofs.Transition.IzarThresholds
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits

/-!
# Stored balance caps at the Heze to Izar upgrade

The upgrade copies each threshold into the registry before it moves balances or initiates exits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base IzarUpgrade Serialization.Ssz

variable {preset : Preset}

/-- Converting the upgraded validators to registry records keeps their thresholds. -/
theorem upgradeValidatorsToIzar_capsValid
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (small : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 48)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    (bounded : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (effective : EffectiveBalancesAligned pre)
    {deriveKey : Vector UInt8 48 → XMSSPubkey} {deriveVrf : Vector UInt8 48 → VRFRoot}
    {vs : Array IzarValidator}
    (ok : upgradeValidatorsToIzar deriveKey deriveVrf
      (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok vs) :
    ∀ v ∈ vs.map record, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  intro v member
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp member
  exact ⟨upgradeValidatorsToIzar_thresholdsBounded ordered electra bounded ok w hw,
    upgradeValidatorsToIzar_thresholdsAligned small aligned effective ok w hw⟩

/-- Legacy exits only change the exit and withdrawal dates. -/
theorem initiateLegacyValidatorExits_capsValid {isLegacy : Validator → Validator → Bool}
    {epoch delay : Epoch} {pre vs out : Array Validator}
    (valid : ∀ v ∈ vs, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (ok : initiateLegacyValidatorExits isLegacy epoch delay pre vs = .ok out) :
    ∀ v ∈ out, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold initiateLegacyValidatorExits at ok
  obtain ⟨withdrawable, -, exits⟩ := bind_ok_iff.mp ok
  obtain ⟨size, each⟩ := legacyValidatorExitsWith_ok_iff.mp exits
  intro v member
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
  have inside : i < vs.size := size ▸ hi
  obtain ⟨old, -, kept, changed⟩ := each i inside
  have cap : out[i].maxEffectiveBalance = vs[i].maxEffectiveBalance := by
    cases h : isLegacy old vs[i] with
    | false => rw [kept h]
    | true =>
      rw [changed h]
      unfold legacyValidatorExit
      repeat' split <;> try rfl
  rw [cap]
  exact valid _ (Array.getElem_mem inside)

/-- Updating effective balances preserves each validator's cap. -/
theorem processEffectiveBalanceUpdates_capsValid {fork : Fork} {s t : BeaconState preset fork}
    (valid : ∀ v ∈ s.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (ok : processEffectiveBalanceUpdates s = .ok t) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold processEffectiveBalanceUpdates at ok
  refine foldlM_ok_invariant (fun a : BeaconState preset fork =>
    ∀ v ∈ a.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0) ?_ valid ok
  intro a i b holds step
  obtain ⟨v, _, _, found, -, -, set⟩ := IzarEffectiveBalance.updateEffectiveBalance_ok step
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro w member
  simp only [BeaconState.putValidator, RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact holds w old
  · exact holds v (Array.mem_of_getElem? found)

private theorem consolidations_keep_registry {pre : BeaconState preset .hegota} {epoch : Epoch}
    {party : BeaconState preset .pq → ValidatorIndex → Except AccessorError ConsolidationParty}
    {cap : BeaconState preset .pq → ValidatorIndex → Except AccessorError Gwei}
    {s t : BeaconState preset .pq} (ok : processConsolidations pre epoch party cap s = .ok t) :
    t.validators = s.validators := by
  unfold processConsolidations at ok
  obtain ⟨pairs, -, fold⟩ := bind_ok_iff.mp ok
  unfold processConsolidationsWith at fold
  refine foldlM_ok_invariant (fun a : BeaconState preset .pq => a.validators = s.validators)
    ?_ rfl fold
  rintro a ⟨source, target⟩ b same step
  simp only [bind_ok_iff] at step
  obtain ⟨_, -, _, -, applied⟩ := step
  split at applied
  · exact (applyConsolidation_validators applied).trans same
  · cases applied
    exact same

private theorem initial_registry {config : Config} {pre : BeaconState preset .hegota}
    {vs : Array Validator} {builders : Builders .pq} {s : BeaconState preset .pq}
    (ok : initial config pre vs builders = .ok s) : s.validators.data = vs := by
  unfold initial at ok
  dsimp only at ok
  split at ok
  · cases ok
    rfl
  · contradiction

private theorem attesting_sets_keep_registry {config : Config} {s t : BeaconState preset .pq}
    (ok : upgradeAttestingSets config s = .ok t) : t.validators = s.validators := by
  unfold upgradeAttestingSets at ok
  obtain ⟨first, previous, ok⟩ := bind_ok_iff.mp ok
  have same : first.validators = s.validators := by
    unfold writeUpgradePreviousSet at previous
    dsimp only at previous
    split at previous
    · obtain ⟨_, -, result⟩ := bind_ok_iff.mp previous
      cases result
      rfl
    · cases previous
      rfl
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, fold⟩ := bind_ok_iff.mp ok
  refine foldlM_ok_invariant (fun a : BeaconState preset .pq => a.validators = s.validators)
    ?_ same fold
  intro a epoch b kept step
  unfold writeUpgradeAttestingSetWith at step
  obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
  obtain ⟨_, -, result⟩ := bind_ok_iff.mp step
  cases result
  exact kept

/-- The successful direct upgrade leaves every stored cap bounded and aligned. -/
theorem upgradeToIzar1880_capsValid
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (small : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 48)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    (bounded : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (effective : EffectiveBalancesAligned pre) {config : Config} {post : BeaconState preset .pq}
    (ok : upgradeToIzar1880 config pre = .ok post) :
    ∀ v ∈ post.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
      v.maxEffectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  unfold upgradeToIzar1880 at ok
  obtain ⟨epoch, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨vs, upgraded, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨builders, payments, withdrawals⟩, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨start, built, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, transfers, ok⟩ := bind_ok_iff.mp ok
  have registry : moved.validators.data = vs.map record := by
    rw [consolidations_keep_registry (mapError_ok_iff.mp transfers), initial_registry built]
  have valid :=
    upgradeValidatorsToIzar_capsValid ordered electra small aligned bounded effective upgraded
  rw [← registry] at valid
  obtain ⟨pending, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨partials, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨exited, exits, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨updated, balances, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, drawn, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lookahead, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨window, -, result⟩ := bind_ok_iff.mp ok
  cases result
  intro v member
  change v ∈ sets.validators.data at member
  rw [attesting_sets_keep_registry (mapError_ok_iff.mp drawn)] at member
  apply processEffectiveBalanceUpdates_capsValid _ balances v member
  exact initiateLegacyValidatorExits_capsValid valid (mapError_ok_iff.mp exits)

end EthLib.Consensus
