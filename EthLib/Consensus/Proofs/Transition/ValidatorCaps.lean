module

public import EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# Validator effective-balance caps

Each validator's effective balance is at most its bound, `capBoundAt`.

Before PQ the bound is the cap of its withdrawal credentials.

From PQ, with compounding credentials, it is the cap or `MAX_EFFECTIVE_BALANCE_ELECTRA`, if larger.

Genesis gives it, and every step keeps it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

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
  have kept := (CapStep.run run caps).1
  obtain ⟨w, read, _⟩ := kept.monotone i v found
  exact ⟨w, read, (kept.frozen i v w found read assigned).2⟩

/-- Each validator reached from genesis has an effective balance at most its bound. -/
theorem Run.effectiveBalance_le_capBoundAt {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ capBoundAt preset x.fork v :=
  (CapStep.run run caps).1.capped
    (fun v member => UInt64.le_trans (genesis.effectiveBalance_capped v member)
      (withdrawalMaxEffectiveBalance_le_capBoundAt v))

/-- Each validator reached from genesis has an effective balance at most the fork's largest cap.

The preset caps are assumed in order (`CapOrder`). -/
theorem Run.effectiveBalance_capped {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ capMaxAt preset x.fork :=
  fun v member => UInt64.le_trans (run.effectiveBalance_le_capBoundAt genesis caps v member)
    (capBoundAt_le_capMaxAt caps x.fork v)

/-- Before PQ, each validator reached from genesis has an effective balance at most its cap. -/
theorem Run.effectiveBalance_capped_of_lt_pq {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (early : x.fork < .pq) :
    ∀ v ∈ x.state.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset x.fork v :=
  fun v member => capBoundAt_of_lt_pq early v ▸
    run.effectiveBalance_le_capBoundAt genesis caps v member

/-- An existing validator's bound cannot decrease along a run, across the PQ upgrade too. -/
theorem Run.validatorCap_mono {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (i : Nat) (v : Validator)
    (found : x.state.validators.data[i]? = some v) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      capBoundAt preset x.fork v ≤ capBoundAt preset y.fork w :=
  (CapStep.run run caps).1.monotone i v found

/-- From PQ, an existing validator's cap cannot decrease along a run.

The cap of a compounding validator is its stored maximum, which only rises. -/
theorem Run.withdrawalMax_mono_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (caps : CapOrder preset) (start : .pq ≤ x.fork)
    (i : Nat) (v : Validator)
    (found : x.state.validators.data[i]? = some v) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset x.fork v ≤
        withdrawalMaxEffectiveBalance preset y.fork w :=
  (CapStep.run run caps).1.stored start i v found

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
