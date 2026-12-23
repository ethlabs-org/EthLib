module

public import EthLib.Consensus.Proofs.Transition.ValidatorStep
import all EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# Validator effective-balance caps

Each validator's effective balance is at most its bound, `capBoundAt`.

Before Izar the bound is the cap of its withdrawal credentials.

From Izar it is `MAX_EFFECTIVE_BALANCE_IZAR`, for every validator.

Genesis gives it, and every step keeps it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Along a step, the bound at each existing index does not fall, given `rise`.

Along a step, an assigned exit stays assigned.

Along a step, a validator with an assigned exit gains no compounding credentials.

Unlike `CapStep`, it holds along every run, from any start.

The Izar upgrade keeps it without the start's registrations.

Only the upgrade to Izar reads `rise`, which says that Izar's cap is at least Electra's. -/
private def CapsRise {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR →
        capBoundAt preset f v ≤ capBoundAt preset h w) ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        (hasCompoundingWithdrawalCredential w = true →
          hasCompoundingWithdrawalCredential v = true))

private theorem CapsRise.refl {f : Fork} (s : BeaconState preset f) : CapsRise s s :=
  fun _ v found => ⟨v, found, fun _ => UInt64.le_refl _, fun assigned => ⟨assigned, id⟩⟩

private theorem CapsRise.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : CapsRise s t) (two : CapsRise t u) : CapsRise s u := by
  intro i v found
  obtain ⟨w, read, le, kept⟩ := one i v found
  obtain ⟨z, readZ, le', kept'⟩ := two i w read
  refine ⟨z, readZ, fun rise => UInt64.le_trans (le rise) (le' rise), fun assigned => ?_⟩
  obtain ⟨assignedW, compW⟩ := kept assigned
  obtain ⟨assignedZ, compZ⟩ := kept' assignedW
  exact ⟨assignedZ, compW ∘ compZ⟩

private theorem CapsRise.of_capStep {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (step : CapStep config s t) : CapsRise s t := by
  intro i v found
  obtain ⟨w, read, le⟩ := step.monotone i v found
  exact ⟨w, read, fun _ => le, fun assigned =>
    ⟨step.unqueued i v w found read assigned, (step.frozen i v w found read assigned).2⟩⟩

/-- The upgrade to Izar keeps `CapsRise` without the registrations of the Heze state.

A Heze bound is at most Electra's cap, and every Izar bound is Izar's cap.

`MergeKeep` still allows a source to take the upgrade epoch as its exit; none does.

That epoch is not `FAR`: a successful upgrade draws the proposers of its own epoch. -/
private theorem CapsRise.upgradeToIzar {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (caps : CapOrder preset)
    (ok : upgradeToIzar config pre = .ok post) : CapsRise pre post := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToIzar_merged ok
  have keeps := mergeCap_merge (Q := False) mergedOk
  obtain ⟨size, -⟩ := computeValidators_spec (upgradeToIzar_validators ok mergedOk)
  have mergedEpoch := removeUnfinalizedPqRegistrations_epoch mergedOk
  -- The upgrade draws the proposers of its own epoch, so the upgrade epoch is not FAR.
  have live : getCurrentEpoch pre ≠ FAR_FUTURE_EPOCH :=
    upgradeToIzar_epoch_ne_far ok (upgradeToIzar_slot ok)
  intro i v found
  obtain ⟨m, read, keep⟩ := keeps.2 i v found
  obtain ⟨inMerged, readEq⟩ := Array.getElem?_eq_some_iff.mp read
  have inPost : i < post.validators.data.size := size ▸ inMerged
  have stepped := computeValidators_step (upgradeToIzar_validators ok mergedOk) i inMerged inPost
  rw [readEq, mergedEpoch] at stepped
  obtain ⟨_, credentials, -, _, lower, _⟩ := upgradePqValidator_epochs stepped
  simp only [upgradePqKeys_withdrawalCredentials, upgradePqKeys_exitEpoch] at credentials lower
  -- Electra's cap is the largest cap at Heze.
  have heze : capMaxAt preset .hegota = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
    simp only [capMaxAt, show ¬Fork.izar ≤ Fork.hegota by decide,
      show Fork.pectra ≤ Fork.hegota by decide, ↓reduceIte]
  refine ⟨_, Array.getElem?_eq_getElem inPost, fun rise => ?_, fun assigned => ⟨?_, ?_⟩⟩
  · rw [capBoundAt_of_izar (Nat.le_refl _)]
    exact UInt64.le_trans (heze ▸ capBoundAt_le_capMaxAt caps .hegota v) rise
  · -- The filter keeps the exit, and the upgrade only lowers it.
    have mExit : m.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      rcases keep.2.2.1 with ⟨same, -⟩ | ⟨-, atEpoch, -⟩
      · rw [same]; exact assigned
      · rw [atEpoch]; exact live
    intro far
    rw [far] at lower
    exact mExit (UInt64.le_antisymm (by
      have bound := m.exitEpoch.toNat_lt
      apply UInt64.le_iff_toNat_le.mpr
      change _ ≤ 18446744073709551615
      omega) lower)
  · intro compound
    rw [← keep.2.1]
    simpa only [hasCompoundingWithdrawalCredential, credentials] using compound

/-- An upgrade keeps `CapsRise`. -/
private theorem CapsRise.upgradeNext {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}} (caps : CapOrder preset)
    (due : upgradeDue config s = true) (ok : upgradeNext config checks s = .ok t) :
    CapsRise s.state t.val.state := by
  by_cases izar : t.val.fork = .izar
  · obtain ⟨state, upgraded, rfl, reached, upgradedOk⟩ := upgradeNext_toIzar ok izar
    rw [reached]
    exact CapsRise.upgradeToIzar caps upgradedOk
  · exact CapsRise.of_capStep (CapStep.upgrade caps ok
      (fun same => (izar same).elim)).1

/-- Every run keeps `CapsRise`, from any start. -/
private theorem Run.capsRise {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (caps : CapOrder preset) : CapsRise x.state y.state := by
  induction run with
  | nil => exact CapsRise.refl _
  | snoc _ step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      exact processUpgrades_induction_due
        (property := fun post => CapsRise _ post.state) (forked := ⟨_, advanced⟩)
        (fun due held next => held.trans (CapsRise.upgradeNext caps due next))
        (ih.trans (CapsRise.of_capStep (CapStep.slot slotOk).1)) upgrades
    | block engine signed _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact ih.trans (CapsRise.of_capStep (CapStep.block caps blockRun.processedOk).1)

/-- A validator with an assigned exit never gains compounding credentials along a run. -/
theorem Run.compounding_of_exit_assigned {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (i : Nat) (v : Validator)
    (found : x.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
  obtain ⟨w, read, -, kept⟩ := run.capsRise caps i v found
  exact ⟨w, read, (kept assigned).2⟩

/-- Each validator reached from genesis has an effective balance at most its bound. -/
theorem Run.effectiveBalance_le_capBoundAt {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ capBoundAt preset x.fork v :=
  (CapStep.run run caps).1.capped
    (fun v member => UInt64.le_trans (genesis.effectiveBalance_capped v member)
      -- Genesis is at Phase 0, before Izar, so no stored cap is read.
      (withdrawalMaxEffectiveBalance_le_capBoundAt fun izar =>
        absurd (genesis.phase0 ▸ izar) (by decide)))

/-- Each validator reached from genesis has an effective balance at most the fork's largest cap.

The preset caps are assumed in order (`CapOrder`). -/
theorem Run.effectiveBalance_capped {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ capMaxAt preset x.fork :=
  fun v member => UInt64.le_trans (run.effectiveBalance_le_capBoundAt genesis caps v member)
    (capBoundAt_le_capMaxAt caps x.fork v)

/-- Before Izar, each validator reached from genesis has an effective balance at most its cap.

From Izar a sweep threshold request can lower the cap below the effective balance. -/
theorem Run.effectiveBalance_capped_of_lt_pq {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (early : x.fork < .izar) :
    ∀ v ∈ x.state.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset x.fork v :=
  fun v member => capBoundAt_of_lt_izar early v ▸
    run.effectiveBalance_le_capBoundAt genesis caps v member

/-- An existing validator's bound cannot decrease along a run, across the Izar upgrade too.

Across that upgrade it needs Izar's cap to be at least Electra's (`izarCap`). -/
theorem Run.validatorCap_mono {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (izarCap : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (i : Nat) (v : Validator)
    (found : x.state.validators.data[i]? = some v) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      capBoundAt preset x.fork v ≤ capBoundAt preset y.fork w := by
  obtain ⟨w, read, le, -⟩ := run.capsRise caps i v found
  exact ⟨w, read, le izarCap⟩

/-- The bound at an existing index cannot decrease during an epoch. -/
theorem processEpoch_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.epoch ok).1.monotone i v found

/-- The bound at an existing index cannot decrease in a proposer slashing. -/
theorem processProposerSlashing_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing f}
    (ok : processProposerSlashing config checks s slashing = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.proposerSlashing ok).1.monotone i v found

/-- The bound at an existing index cannot decrease in an attester slashing. -/
theorem processAttesterSlashing_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.attesterSlashing ok).1.monotone i v found

/-- The bound at an existing index cannot decrease in a deposit. -/
theorem processDeposit_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.processDeposit ok).1.monotone i v found

/-- The bound at an existing index cannot decrease in a voluntary exit. -/
theorem processVoluntaryExit_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks s signed = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.exit (processVoluntaryExit_initiates ok)).1.monotone i v found

/-- The bound at an existing index cannot decrease in a change of BLS credentials. -/
theorem processBlsToExecutionChange_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.blsChange ok).1.monotone i v found

/-- The bound at an existing index cannot decrease in a withdrawal request. -/
theorem processWithdrawalRequest_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.withdrawalRequest ok).1.monotone i v found

/-- The bound at an existing index cannot decrease in a consolidation request.

The preset caps are assumed in order (`CapOrder`). -/
theorem processConsolidationRequest_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (caps : CapOrder preset)
    (ok : processConsolidationRequest config s electra request = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.consolidationRequest caps ok).1.monotone i v found

/-- One epoch keeps each effective balance at most its bound. -/
theorem processEpoch_capped {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) (capped : EffectiveBalancesCapped s) :
    EffectiveBalancesCapped t :=
  (CapStep.epoch ok).1.capped capped

/-- One slot keeps each effective balance at most its bound. -/
theorem advanceSlot_capped {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) (capped : EffectiveBalancesCapped s) :
    EffectiveBalancesCapped t :=
  (CapStep.slot ok).1.capped capped

/-- A block keeps each effective balance at most its bound, at every fork.

The preset caps are assumed in order (`CapOrder`), so a switch to compounding keeps the bound. -/
theorem processBlock_capped {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t) (capped : EffectiveBalancesCapped s) :
    EffectiveBalancesCapped t :=
  (CapStep.block caps ok).1.capped capped

/-- The upgrade to the next fork keeps each effective balance at most the cap of its validator.

The caps of the preset are assumed in order.

The largest balance before Electra must be at most the least one from Electra.

That one must be at most the largest one for compounding credentials. -/
theorem upgradeNext_capped {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (ok : upgradeNext config checks s = .ok t) (capped : EffectiveBalancesCapped s.state) :
    EffectiveBalancesCapped t.val.state :=
  CapStep.upgrade_capped caps ok capped

/-- The epoch prefix before payments preserves effective-balance caps. -/
theorem capped_epochBeforePayments
    {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t)
    (capped : EffectiveBalancesCapped s) : EffectiveBalancesCapped t := by
  rw [epochBeforePayments_eq_run] at ok
  exact (CapStep.epochTrace (EpochTrace.run_ok_iff.mp ok)).capped capped

/-- The bound at an existing index cannot decrease during a block. -/
theorem processBlock_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.block caps ok).1.monotone i v found

end EthLib.Consensus
