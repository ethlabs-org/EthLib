module

public import EthLib.Consensus.Transition.UpgradeIzar
public import EthLib.Consensus.Proofs.Transition.IzarThresholds
import EthLib.Consensus.Proofs.Transition.IzarCapAtDeposit
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.IzarValidators
import EthLib.Consensus.Proofs.Transition.LegacyDeposits
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
import EthLib.Consensus.Proofs.Transition.UpgradeSweepThreshold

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
    (aligned : MaxEffectiveBalancesAligned preset)
    -- A leftover deposit can give its validator the Izar maximum.
    (izarAligned : preset.MAX_EFFECTIVE_BALANCE_IZAR % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    {pre : BeaconState preset .hegota}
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
  obtain ⟨partials, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨exited, exits, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨deposited, leftovers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨updated, balances, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, drawn, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lookahead, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨window, -, result⟩ := bind_ok_iff.mp ok
  cases result
  intro v member
  change v ∈ sets.validators.data at member
  rw [attesting_sets_keep_registry (mapError_ok_iff.mp drawn)] at member
  apply processEffectiveBalanceUpdates_capsValid _ balances v member
  -- A leftover deposit adds a validator whose cap comes from its credentials.
  intro v member
  rcases (processLegacyDeposits_mem leftovers).2 v member with old | ⟨_, d, -, rfl⟩
  · exact initiateLegacyValidatorExits_capsValid valid (mapError_ok_iff.mp exits) v old
  · exact ⟨getDepositMaxEffectiveBalance_le_izar, getDepositMaxEffectiveBalance_aligned izarAligned⟩

/-! ## Bounds without alignment -/

/-- Legacy exits keep each validator's credentials, effective balance and stored maximum. -/
theorem initiateLegacyValidatorExits_keeps {isLegacy : Validator → Validator → Bool}
    {epoch delay : Epoch} {pre vs out : Array Validator} (property : Validator → Prop)
    (keeps : ∀ v w : Validator, w.withdrawalCredentials = v.withdrawalCredentials →
      w.effectiveBalance = v.effectiveBalance → w.maxEffectiveBalance = v.maxEffectiveBalance →
      property v → property w)
    (valid : ∀ v ∈ vs, property v)
    (ok : initiateLegacyValidatorExits isLegacy epoch delay pre vs = .ok out) :
    ∀ v ∈ out, property v := by
  unfold initiateLegacyValidatorExits at ok
  obtain ⟨withdrawable, -, exits⟩ := bind_ok_iff.mp ok
  obtain ⟨size, each⟩ := legacyValidatorExitsWith_ok_iff.mp exits
  intro v member
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
  have inside : i < vs.size := size ▸ hi
  obtain ⟨old, -, kept, changed⟩ := each i inside
  have fields : out[i].withdrawalCredentials = vs[i].withdrawalCredentials ∧
      out[i].effectiveBalance = vs[i].effectiveBalance ∧
      out[i].maxEffectiveBalance = vs[i].maxEffectiveBalance := by
    cases h : isLegacy old vs[i] with
    | false => rw [kept h]; exact ⟨rfl, rfl, rfl⟩
    | true =>
      rw [changed h]
      unfold legacyValidatorExit
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl⟩
  exact keeps _ _ fields.1 fields.2.1 fields.2.2 (valid _ (Array.getElem_mem inside))

/-- From Izar the effective balance update keeps each credential and stored maximum.

It keeps the effective balance or sets one at most the stored maximum. -/
theorem processEffectiveBalanceUpdates_keeps {fork : Fork} {s t : BeaconState preset fork}
    (izar : .izar ≤ fork) (property : Validator → Prop)
    (keeps : ∀ (v : Validator) (r : Gwei),
      (r = v.effectiveBalance ∨ r ≤ v.maxEffectiveBalance) →
      property v → property { v with effectiveBalance := r })
    (valid : ∀ v ∈ s.validators.data, property v)
    (ok : processEffectiveBalanceUpdates s = .ok t) :
    ∀ v ∈ t.validators.data, property v := by
  unfold processEffectiveBalanceUpdates at ok
  refine foldlM_ok_invariant (fun a : BeaconState preset fork =>
    ∀ v ∈ a.validators.data, property v) ?_ valid ok
  intro a i b holds step
  obtain ⟨v, _, r, found, -, computed, set⟩ := IzarEffectiveBalance.updateEffectiveBalance_ok step
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro w member
  simp only [BeaconState.putValidator, RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact holds w old
  · refine keeps v r ?_ (holds v (Array.mem_of_getElem? found))
    obtain ⟨down, up, -, -, rEq⟩ := IzarEffectiveBalance.updatedEffectiveBalance_toNat computed
    simp only [maxEffectiveBalanceAtFork, izar, ↓reduceIte] at rEq
    rcases ConsolidationRounding.updated_cases (inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      (down := down.toNat) (up := up.toNat) (cap := v.maxEffectiveBalance.toNat)
      (old := v.effectiveBalance.toNat) (bal := _) with same | lower
    · exact .inl (UInt64.toNat_inj.mp (rEq.trans same))
    · refine .inr (UInt64.le_iff_toNat_le.mpr ?_)
      rw [rEq, lower]
      exact Nat.min_le_right _ _

/-- Take a property of every validator record after the conversion.

It holds after the direct upgrade when the exits and the effective balance update keep it. -/
private theorem upgradeToIzar1880_of_records {pre : BeaconState preset .hegota}
    {config : Config} {post : BeaconState preset .pq} (property : Validator → Prop)
    -- A change keeping the credentials, the effective balance and the maximum keeps the property.
    (exitKeeps : ∀ v w : Validator, w.withdrawalCredentials = v.withdrawalCredentials →
      w.effectiveBalance = v.effectiveBalance → w.maxEffectiveBalance = v.maxEffectiveBalance →
      property v → property w)
    -- An update to the same effective balance, or to one within the maximum, keeps it.
    (updateKeeps : ∀ (v : Validator) (r : Gwei),
      (r = v.effectiveBalance ∨ r ≤ v.maxEffectiveBalance) →
      property v → property { v with effectiveBalance := r })
    -- Each validator of a leftover deposit has it.
    (leftover : ∀ epoch withdrawable d, property (leftoverValidator preset epoch withdrawable d))
    -- The direct upgrade from Heze takes `pre` to `post`.
    (ok : upgradeToIzar1880 config pre = .ok post)
    -- Every record that the conversion of the validators of `pre` gives has it.
    (converted : ∀ vs : Array IzarValidator,
      upgradeValidatorsToIzar computeLegacyXmssPubkey computeLegacyVrfRoot
        (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok vs →
      ∀ v ∈ vs.map record, property v) :
    -- Every validator of `post` has it.
    ∀ v ∈ post.validators.data, property v := by
  unfold upgradeToIzar1880 at ok
  obtain ⟨epoch, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨vs, upgraded, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨builders, payments, withdrawals⟩, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨start, built, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, transfers, ok⟩ := bind_ok_iff.mp ok
  have registry : moved.validators.data = vs.map record := by
    rw [consolidations_keep_registry (mapError_ok_iff.mp transfers), initial_registry built]
  have valid := converted vs upgraded
  rw [← registry] at valid
  obtain ⟨partials, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨exited, exits, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨deposited, leftovers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨updated, balances, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, drawn, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lookahead, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨window, -, result⟩ := bind_ok_iff.mp ok
  cases result
  intro v member
  change v ∈ sets.validators.data at member
  rw [attesting_sets_keep_registry (mapError_ok_iff.mp drawn)] at member
  refine processEffectiveBalanceUpdates_keeps (by decide) property updateKeeps ?_ balances v member
  intro v member
  rcases (processLegacyDeposits_mem leftovers).2 v member with old | ⟨_, d, -, rfl⟩
  · exact initiateLegacyValidatorExits_keeps property exitKeeps valid (mapError_ok_iff.mp exits) v
      old
  · exact leftover _ _ d

/-- **After the direct upgrade, every stored maximum is at most `MAX_EFFECTIVE_BALANCE_IZAR`.**

It needs the Electra cap at most the Izar cap.

It also needs the Heze effective balances at most the Izar cap. -/
theorem upgradeToIzar1880_capsBounded {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (bounded : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {config : Config} (ok : upgradeToIzar1880 config pre = .ok post) :
    ∀ v ∈ post.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
  upgradeToIzar1880_of_records (·.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fun _ _ _ _ same held => same ▸ held) (fun _ _ _ held => held)
    (fun _ _ _ => getDepositMaxEffectiveBalance_le_izar) ok
    fun _ upgraded v member => by
      obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp member
      exact upgradeValidatorsToIzar_thresholdsBounded ordered electra bounded upgraded w hw

/-- **After the direct upgrade, every effective balance is at most its validator's stored maximum.**

A registered threshold is raised to the effective balance.

Any other validator stores its Heze maximum, which `within` puts at or above that balance.

The effective balance update then keeps the balance or sets one at most the stored maximum. -/
theorem upgradeToIzar1880_effectiveBalance_le {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} {config : Config}
    (within : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ getMaxEffectiveBalance preset v)
    (ok : upgradeToIzar1880 config pre = .ok post) :
    ∀ v ∈ post.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance :=
  upgradeToIzar1880_of_records (fun v => v.effectiveBalance ≤ v.maxEffectiveBalance)
    (fun _ _ _ effective cap held => effective ▸ cap ▸ held)
    (fun _ _ choice held => choice.elim (fun same => same ▸ held) id)
    (fun _ _ _ => Std.min_le_right) ok
    fun vs upgraded v member => by
      obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp member
      obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem hw
      have after := Array.getElem?_eq_getElem inside
      obtain ⟨old, before, cap⟩ := upgradeValidatorsToIzar_maxEffectiveBalance upgraded after
      obtain ⟨-, -, effective, -⟩ := upgradeValidatorsToIzar_fields upgraded before after
      change vs[i].effectiveBalance ≤ vs[i].maxEffectiveBalance
      rw [effective]
      rcases cap with same | ⟨_, -, -, -, same⟩ <;> rw [same]
      · exact within old (Array.mem_of_getElem? before)
      · exact effective_le_upgradeSweepThreshold

/-- **After the direct upgrade, every validator has zero withdrawal credentials.**

Each effective balance is then at most `MAX_EFFECTIVE_BALANCE_IZAR`, if the Heze ones are.

The effective balance needs the stored maxima bounded too, which `capsBounded` gives. -/
theorem upgradeToIzar1880_credentials_effective {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} {config : Config}
    (ok : upgradeToIzar1880 config pre = .ok post) :
    ∀ v ∈ post.validators.data, v.withdrawalCredentials = Vector.replicate 32 0 ∧
      ((∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
        (∀ v ∈ post.validators.data,
          v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
        v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) := by
  intro v member
  refine ⟨?_, fun bounded stored => ?_⟩
  · refine upgradeToIzar1880_of_records (·.withdrawalCredentials = Vector.replicate 32 0)
      (fun _ _ same _ _ held => same.trans held) (fun _ _ _ held => held)
      (fun _ _ _ => rfl) ok
      (fun _ _ v member => ?_) v member
    obtain ⟨w, -, rfl⟩ := Array.mem_map.mp member
    rfl
  · -- The effective balance stays at most the Izar cap when the stored maximum is.
    have both := upgradeToIzar1880_of_records
      (fun v => v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR →
        v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
      (fun _ _ _ effective cap held capW => effective ▸ held (cap ▸ capW))
      (fun v r choice held capV => by
        rcases choice with rfl | low
        · exact held capV
        · exact UInt64.le_trans low capV)
      (fun _ _ _ cap => UInt64.le_trans Std.min_le_right cap) ok
      (fun vs upgraded w member _ => by
        obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp member
        obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hx
        have inside : i < pre.validators.data.size := upgradeValidatorsToIzar_size upgraded ▸ hi
        obtain ⟨-, -, effective, -⟩ := upgradeValidatorsToIzar_fields upgraded
          (Array.getElem?_eq_getElem inside) (Array.getElem?_eq_getElem hi)
        change vs[i].effectiveBalance ≤ _
        rw [effective]
        exact bounded _ (Array.getElem_mem inside))
    exact both v member (stored v member)

end EthLib.Consensus
