module

public import EthLib.Consensus.Proofs.Transition.ValidatorStep
import EthLib.Consensus.Proofs.Transition.StoredBound
import all EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# Validator effective-balance caps

Each validator's effective balance is at most its bound, `capBoundAt`.

Before Izar the bound is the cap of its withdrawal credentials.

From Izar it is `MAX_EFFECTIVE_BALANCE_IZAR`, for every validator.

From Izar the effective balance is also at most the validator's own stored maximum.

Genesis gives it, and every step keeps it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A validator with an assigned exit never gains compounding credentials along a run.

A run that crosses into Izar needs Izar's cap to be at least Electra's (`order`). -/
theorem Run.compounding_of_exit_assigned
    -- A run from `x` to `y`.
    {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A run that crosses into Izar needs Izar's cap to be at least Electra's.
    (order : x.fork < .izar → .izar ≤ y.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A position `i` of the registry and a validator `v`.
    (i : Nat) (v : Validator)
    -- The registry of `x` holds `v` at `i`.
    (found : x.state.validators.data[i]? = some v)
    -- The exit epoch of `v` is assigned.
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- The registry of `y` holds some `w` at `i`.
    ∃ w, y.state.validators.data[i]? = some w ∧
      -- If `w` has compounding credentials, then `v` had them.
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
  have step := (CapStep.run run caps order).1
  obtain ⟨w, read, -⟩ := step.monotone i v found
  exact ⟨w, read, (step.frozen i v w found read assigned).2⟩

/-- Each validator reached from genesis has an effective balance at most its bound.

A run that reaches Izar needs Izar's cap to be at least Electra's (`order`). -/
theorem Run.effectiveBalance_le_capBoundAt {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (order : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ capBoundAt preset x.fork v :=
  -- Genesis is at Phase 0, before Izar, so no stored cap is read there.
  (CapStep.run run caps fun _ late => order late).1.capped
    (fun izar => absurd (genesis.phase0 ▸ izar) (by decide))
    (fun v member => UInt64.le_trans (genesis.effectiveBalance_capped v member)
      (maxEffectiveBalanceAtFork_le_capBoundAt fun izar =>
        absurd (genesis.phase0 ▸ izar) (by decide)))

/-- Each validator reached from genesis has an effective balance at most the fork's largest cap.

The preset caps are assumed in order (`CapOrder`), and across Izar by `order`. -/
theorem Run.effectiveBalance_capped {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (order : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ capMaxAt preset x.fork :=
  fun v member => UInt64.le_trans (run.effectiveBalance_le_capBoundAt genesis caps order v member)
    (capBoundAt_le_capMaxAt caps x.fork v)

/-- Before Izar, each validator reached from genesis has an effective balance at most its cap.

From Izar, see `Run.effectiveBalance_le_maxEffectiveBalance`. -/
theorem Run.effectiveBalance_capped_of_lt_pq {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (early : x.fork < .izar) :
    ∀ v ∈ x.state.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset x.fork v :=
  fun v member => capBoundAt_of_lt_izar early v ▸
    run.effectiveBalance_le_capBoundAt genesis caps
      (fun late => (Nat.not_le_of_lt early late).elim) v member

/-- An existing validator's bound cannot decrease along a run.

A run that crosses into Izar needs Izar's cap to be at least Electra's (`order`). -/
theorem Run.validatorCap_mono
    -- A run from `x` to `y`.
    {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A run that crosses into Izar needs Izar's cap to be at least Electra's.
    (order : x.fork < .izar → .izar ≤ y.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A position `i` of the registry and a validator `v`.
    (i : Nat) (v : Validator)
    -- The registry of `x` holds `v` at `i`.
    (found : x.state.validators.data[i]? = some v) :
    -- The registry of `y` holds some `w` at `i`.
    ∃ w, y.state.validators.data[i]? = some w ∧
      -- The bound of `v` at the fork of `x` is at most the bound of `w` at the fork of `y`.
      capBoundAt preset x.fork v ≤ capBoundAt preset y.fork w :=
  (CapStep.run run caps order).1.monotone i v found

/-- The fork upgrades of a slot lower no bound of an existing validator.

Before Izar the bound `capBoundAt` is the cap of the validator. -/
theorem processUpgrades_validatorCap_mono
    -- The states before and after the upgrades.
    {s t : ForkedBeaconState preset}
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Upgrades that cross Izar do not lower the largest cap.
    (order : s.fork < .izar → .izar ≤ t.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The upgrades due take `s` to `t`.
    (ok : processUpgrades config checks s = .ok t)
    -- A position `i` of the registry and a validator `u`.
    (i : Nat) (u : Validator)
    -- The registry of `s` holds `u` at `i`.
    (found : s.state.validators.data[i]? = some u) :
    -- The registry of `t` holds some `w` at `i`.
    ∃ w, t.state.validators.data[i]? = some w ∧
      -- The bound of `u` at the fork of `s` is at most the bound of `w` at the fork of `t`.
      capBoundAt preset s.fork u ≤ capBoundAt preset t.fork w :=
  (CapStep.processUpgrades caps order ok).monotone i u found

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

/-- One epoch keeps each effective balance at most its bound.

From Izar it needs each stored cap within Izar's (`stored`). -/
theorem processEpoch_capped {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t)
    (stored : .izar ≤ f → ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (capped : EffectiveBalancesCapped s) : EffectiveBalancesCapped t :=
  (CapStep.epoch ok).1.capped stored capped

/-- One slot keeps each effective balance at most its bound.

From Izar it needs each stored cap within Izar's (`stored`). -/
theorem advanceSlot_capped {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t)
    (stored : .izar ≤ f → ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (capped : EffectiveBalancesCapped s) : EffectiveBalancesCapped t :=
  (CapStep.slot ok).1.capped stored capped

/-- A block keeps each effective balance at most its bound, at every fork.

The preset caps are assumed in order (`CapOrder`), so a switch to compounding keeps the bound.

From Izar it needs each stored cap within Izar's (`stored`). -/
theorem processBlock_capped {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t)
    (stored : .izar ≤ f → ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (capped : EffectiveBalancesCapped s) : EffectiveBalancesCapped t :=
  (CapStep.block caps ok).1.capped stored capped

/-- The upgrade to the next fork keeps each effective balance at most the cap of its validator.

The caps of the preset are assumed in order.

The largest balance before Electra must be at most the least one from Electra.

That one must be at most the largest one for compounding credentials.

An upgrade into Izar needs Izar's cap to be at least Electra's (`order`). -/
theorem upgradeNext_capped {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (caps : CapOrder preset)
    (order : s.fork < .izar → .izar ≤ t.val.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (ok : upgradeNext config checks s = .ok t) (capped : EffectiveBalancesCapped s.state) :
    EffectiveBalancesCapped t.val.state :=
  CapStep.upgrade_capped caps order ok capped

/-- The epoch prefix before payments preserves effective-balance caps.

From Izar it needs each stored cap within Izar's (`stored`). -/
theorem capped_epochBeforePayments
    {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t)
    (stored : .izar ≤ fork → ∀ v ∈ s.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (capped : EffectiveBalancesCapped s) : EffectiveBalancesCapped t := by
  rw [epochBeforePayments_eq_run] at ok
  exact (CapStep.epochTrace (EpochTrace.run_ok_iff.mp ok)).capped stored capped

/-- The bound at an existing index cannot decrease during a block. -/
theorem processBlock_validatorCap_mono {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      capBoundAt preset f v ≤ capBoundAt preset f w :=
  (CapStep.block caps ok).1.monotone i v found

/-- **A slot that ends from Izar keeps each effective balance at most its stored maximum.**

The slot may cross the upgrade into Izar.

A slot that starts before Izar needs each effective balance at most its bound (`capped`).

A slot that starts from Izar needs it at most the stored maximum (`within`). -/
theorem effectiveBalance_le_maxEffectiveBalance_advanceSlotAcross {s t : ForkedBeaconState preset}
    (caps : CapOrder preset) (ok : advanceSlotAcross config checks s = .ok t)
    (capped : s.fork < .izar → EffectiveBalancesCapped s.state)
    (within : .izar ≤ s.fork → ∀ v ∈ s.state.validators.data,
      v.effectiveBalance ≤ v.maxEffectiveBalance)
    (izar : .izar ≤ t.fork) :
    ∀ v ∈ t.state.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  -- Before Izar each balance is within its cap, and from Izar within the stored maximum.
  let Law (s : ForkedBeaconState preset) : Prop :=
    (s.fork < .izar → EffectiveBalancesCapped s.state) ∧
      (.izar ≤ s.fork → ∀ v ∈ s.state.validators.data,
        v.effectiveBalance ≤ v.maxEffectiveBalance)
  suffices law : Law t from law.2 izar
  refine processUpgrades_induction (property := Law) ?_ ?_ upgrades
  · intro s t law upgraded
    have early : s.fork < .izar :=
      Nat.lt_of_not_le fun late => StoredBound.upgradeNext_ne_ok_of_izar late upgraded
    refine ⟨fun before => upgradeNext_capped caps
      (fun _ late => absurd late (Nat.not_le_of_lt before)) upgraded (law.1 early),
      fun late => ?_⟩
    obtain ⟨state, post, rfl, reached, upgradeOk⟩ :=
      upgradeNext_toPq upgraded (upgradeNext_pq_of_izar_le upgraded late)
    rw [reached]
    refine upgradeToIzar1880_effectiveBalance_le (fun v member => ?_) upgradeOk
    have heze : Fork.hegota < .izar := by decide
    have capped := law.1 heze v member
    rw [capBoundAt_of_lt_izar heze] at capped
    exact capped
  · exact ⟨fun early => advanceSlot_capped slotOk
        (fun late => absurd late (Nat.not_le_of_lt early)) (capped early),
      fun late => effectiveBalance_le_maxEffectiveBalance_advanceSlot late slotOk (within late)⟩

/-- **From Izar, every effective balance is at most the validator's own stored maximum.**

This holds for every validator of a state that a run from genesis reaches, exited or not.

The upgrade into Izar stores at least the effective balance.

A deposit caps the balance of the validator it adds, and an epoch caps each balance it updates.

No later step writes a stored maximum. The caps of the preset are assumed in order. -/
theorem Run.effectiveBalance_le_maxEffectiveBalance {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (izar : .izar ≤ x.fork) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance := by
  induction run with
  | nil => exact absurd (genesis.phase0 ▸ izar) (by decide)
  | @snoc m l pre step ih =>
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact effectiveBalance_le_maxEffectiveBalance_processBlock izar blockRun.processedOk (ih izar)
    | slot ok =>
      exact effectiveBalance_le_maxEffectiveBalance_advanceSlotAcross caps ok
        (fun early => pre.effectiveBalance_le_capBoundAt genesis caps
          (fun late => absurd late (Nat.not_le_of_lt early))) ih izar

end EthLib.Consensus
