module

public import EthLib.Consensus.Proofs.Transition.ValidatorStep
import all EthLib.Consensus.Proofs.Transition.ValidatorStep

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

/-- Along a step, the bound at each existing index does not fall.

An assigned exit stays assigned.

A validator with an assigned exit gains no compounding credentials.

Unlike `CapStep`, it holds along every run, from any start.

The PQ upgrade keeps it without the start's registrations. -/
private def CapsRise {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ capBoundAt preset f v ≤ capBoundAt preset h w ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        (hasCompoundingWithdrawalCredential w = true →
          hasCompoundingWithdrawalCredential v = true))

private theorem CapsRise.refl {f : Fork} (s : BeaconState preset f) : CapsRise s s :=
  fun _ v found => ⟨v, found, UInt64.le_refl _, fun assigned => ⟨assigned, id⟩⟩

private theorem CapsRise.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : CapsRise s t) (two : CapsRise t u) : CapsRise s u := by
  intro i v found
  obtain ⟨w, read, le, kept⟩ := one i v found
  obtain ⟨z, readZ, le', kept'⟩ := two i w read
  refine ⟨z, readZ, UInt64.le_trans le le', fun assigned => ?_⟩
  obtain ⟨assignedW, compW⟩ := kept assigned
  obtain ⟨assignedZ, compZ⟩ := kept' assignedW
  exact ⟨assignedZ, compW ∘ compZ⟩

private theorem CapsRise.of_capStep {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (step : CapStep config s t) : CapsRise s t := by
  intro i v found
  obtain ⟨w, read, le⟩ := step.monotone i v found
  exact ⟨w, read, le, fun assigned =>
    ⟨(step.unqueued i v w found read assigned).1, (step.frozen i v w found read assigned).2⟩⟩

/-- The upgrade to PQ keeps `CapsRise` without the registrations of the Heze state.

A merged source may take the upgrade epoch as its exit.

That epoch is not `FAR`.

A successful upgrade computes the first exit epoch after it, which fits 64 bits. -/
private theorem CapsRise.upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (caps : CapOrder preset)
    (ok : upgradeToPq config pre = .ok post) : CapsRise pre post := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged ok
  have keeps := mergeCap_merge (Q := False) (fun impossible => impossible.elim) mergedOk
  obtain ⟨size, spec⟩ := computeValidators_spec (upgradeToPq_validators ok mergedOk)
  have mergedEpoch := mergeConsolidationRegistrations_epoch mergedOk
  -- The upgrade restarts the queues at an exit epoch after the upgrade epoch, so that is not FAR.
  have live : getCurrentEpoch pre ≠ FAR_FUTURE_EPOCH := by
    obtain ⟨_, _, first, -⟩ := upgradeToPq_departureQueues ok
    have fits := (computeActivationExitEpoch_ok_iff.mp first).1
    intro far
    rw [far] at fits
    exact absurd fits (by change ¬ 18446744073709551615 + 1 + _ < _; omega)
  intro i v found
  obtain ⟨m, read, keep⟩ := keeps.2 i v found
  obtain ⟨inMerged, readEq⟩ := Array.getElem?_eq_some_iff.mp read
  have inPost : i < post.validators.data.size := size ▸ inMerged
  have stepped := spec i inMerged inPost
  rw [readEq, mergedEpoch] at stepped
  obtain ⟨_, credentials, effective, _, lower, _⟩ := upgradePqValidator_epochs stepped
  refine ⟨_, Array.getElem?_eq_getElem inPost,
    (mergeCap_capBound caps keep credentials effective).1, fun assigned => ⟨?_, ?_⟩⟩
  · -- The merge keeps the exit or sets the upgrade epoch, and the upgrade only lowers it.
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
  by_cases pq : Fork.pq ≤ t.val.fork
  · obtain ⟨state, upgraded, rfl, reached, upgradedOk⟩ := upgradeNext_toPq ok pq
    rw [reached]
    exact CapsRise.upgradeToPq caps upgradedOk
  · have notPq (same : t.val.fork = .pq) : False := pq (by rw [same]; decide)
    exact CapsRise.of_capStep (CapStep.upgrade caps (fun same => (notPq same).elim) ok
      (fun same => (notPq same).elim)).1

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
  (CapStep.run_of_genesis run genesis caps).1.capped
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
      capBoundAt preset x.fork v ≤ capBoundAt preset y.fork w := by
  obtain ⟨w, read, le, -⟩ := run.capsRise caps i v found
  exact ⟨w, read, le⟩

/-- From PQ, an existing validator's cap cannot decrease along a run.

The cap of a compounding validator is its stored maximum, which only rises. -/
theorem Run.withdrawalMax_mono_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (caps : CapOrder preset) (start : .pq ≤ x.fork)
    (i : Nat) (v : Validator)
    (found : x.state.validators.data[i]? = some v) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset x.fork v ≤
        withdrawalMaxEffectiveBalance preset y.fork w :=
  -- Starting at PQ, no run starts before PQ, so the registrations are not asked.
  (CapStep.run run caps fun _ _ early => absurd start (Nat.not_le_of_lt early)).1.stored
    start i v found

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
