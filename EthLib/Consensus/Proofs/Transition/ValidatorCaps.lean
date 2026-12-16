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

Along a step, an assigned exit stays assigned.

Along a step, a validator with an assigned exit gains no compounding credentials.

Unlike `CapStep`, it holds along every run, from any start.

The PQ upgrade keeps it without the start's registrations. -/
private def CapsRise {f h : Fork} (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ capBoundAt preset f v ≤ capBoundAt preset h w ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH)

private theorem CapsRise.refl {f : Fork} (s : BeaconState preset f) : CapsRise s s :=
  fun _ v found => ⟨v, found, UInt64.le_refl _, id⟩

private theorem CapsRise.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : CapsRise s t) (two : CapsRise t u) : CapsRise s u := by
  intro i v found
  obtain ⟨w, read, le, kept⟩ := one i v found
  obtain ⟨z, readZ, le', kept'⟩ := two i w read
  exact ⟨z, readZ, UInt64.le_trans le le', kept' ∘ kept⟩

private theorem CapsRise.of_capStep {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (step : CapStep config s t) : CapsRise s t := by
  intro i v found
  obtain ⟨w, read, le⟩ := step.monotone i v found
  exact ⟨w, read, le, step.unqueued i v w found read⟩

/-- The upgrade to PQ keeps `CapsRise` without the registrations of the Heze state.

A merged source may take the upgrade epoch as its exit.

The threshold pass may give compounding credentials to a registered validator with an exit.

So `CapsRise` says nothing of them (spec 50179bbb9).

That epoch is not `FAR`: a successful upgrade writes the set of the epoch after it. -/
private theorem CapsRise.upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (caps : CapOrder preset)
    (ok : upgradeToPq config pre = .ok post) : CapsRise pre post := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged ok
  have keeps := mergeCap_merge (Q := False) (fun impossible => impossible.elim) mergedOk
  obtain ⟨size, -⟩ := computeValidators_spec (upgradeToPq_validators ok mergedOk)
  have mergedEpoch := mergeConsolidationRegistrations_epoch mergedOk
  -- The upgrade writes the set of the epoch after its own, so the upgrade epoch is not FAR.
  have live : getCurrentEpoch pre ≠ FAR_FUTURE_EPOCH := by
    have fits := upgradeToPq_epoch_lt ok
    intro far
    rw [far] at fits
    exact absurd fits (by change ¬ 18446744073709551615 + 1 < _; omega)
  intro i v found
  obtain ⟨m, read, keep⟩ := keeps.2 i v found
  obtain ⟨inMerged, readEq⟩ := Array.getElem?_eq_some_iff.mp read
  have inPost : i < post.validators.data.size := size ▸ inMerged
  have stepped := computeValidators_step (upgradeToPq_validators ok mergedOk) i inMerged inPost
  rw [readEq, mergedEpoch] at stepped
  obtain ⟨_, _, _, _, lower, _⟩ := upgradePqValidator_epochs stepped
  simp only [upgradeSweepThreshold_exitEpoch, upgradePqKeys_exitEpoch] at lower
  refine ⟨_, Array.getElem?_eq_getElem inPost,
    (upgradeToPq_at caps ok found (Array.getElem?_eq_getElem inPost)).2.1, fun assigned => ?_⟩
  -- The merge keeps the exit or sets the upgrade epoch, and the upgrade only lowers it.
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

/-- A validator with an assigned exit never gains compounding credentials along a run.

A run that reaches PQ needs every Heze registration to name an eligible validator.

On an arbitrary state the threshold pass makes a registered `0x01` validator with an exit `0x02`.

That is spec 50179bbb9. -/
theorem Run.compounding_of_exit_assigned {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (caps : CapOrder preset)
    (registered : .pq ≤ y.fork → ∀ (heze : .hegota ≤ x.fork) (before : x.fork < .pq),
      RegisteredValidatorsEligible x.state ⟨heze, before⟩)
    (i : Nat) (v : Validator)
    (found : x.state.validators.data[i]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) := by
  have step := (CapStep.run run caps registered).1
  obtain ⟨w, read, -⟩ := step.monotone i v found
  exact ⟨w, read, (step.frozen i v w found read assigned).2⟩

/-- Each validator reached from genesis has an effective balance at most its bound. -/
theorem Run.effectiveBalance_le_capBoundAt {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ capBoundAt preset x.fork v :=
  (CapStep.run_of_genesis run genesis caps).1.capped
    (fun v member => UInt64.le_trans (genesis.effectiveBalance_capped v member)
      (withdrawalMaxEffectiveBalance_le_capBoundAt v))

/-- From PQ, every sweep threshold reached from genesis is at least `MIN_ACTIVATION_BALANCE`.

The preset caps are assumed in order (`CapOrder`). -/
theorem Run.sweepThresholdsFloored {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) : SweepThresholdsFloored x.state :=
  (CapStep.run_of_genesis run genesis caps).1.floored caps fun late => by
    rw [genesis.phase0] at late
    exact absurd late (by decide)

/-- From PQ, every sweep threshold reached from genesis is at most `MAX_EFFECTIVE_BALANCE_PQ`.

The preset caps are assumed in order (`CapOrder`). -/
theorem Run.sweepThresholdsBounded {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) : SweepThresholdsBounded x.state :=
  (CapStep.run_of_genesis run genesis caps).1.bounded caps
    (fun v member => UInt64.le_trans (genesis.effectiveBalance_capped v member)
      (withdrawalMaxEffectiveBalance_le_capBoundAt v)) fun late => by
    rw [genesis.phase0] at late
    exact absurd late (by decide)

/-- Each validator reached from genesis has an effective balance at most the fork's largest cap.

The preset caps are assumed in order (`CapOrder`). -/
theorem Run.effectiveBalance_capped {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) :
    ∀ v ∈ x.state.validators.data, v.effectiveBalance ≤ capMaxAt preset x.fork :=
  fun v member => UInt64.le_trans (run.effectiveBalance_le_capBoundAt genesis caps v member)
    (capBoundAt_le_capMaxAt_of_mem caps (run.sweepThresholdsBounded genesis caps) member)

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

/-- One epoch keeps each sweep threshold at most `MAX_EFFECTIVE_BALANCE_PQ`.

The effective balances before it must be within their bounds. -/
theorem processEpoch_sweepThresholdsBounded {f : Fork} {s t : BeaconState preset f}
    (caps : CapOrder preset) (ok : processEpoch config checks s = .ok t)
    (capped : EffectiveBalancesCapped s) (bounded : SweepThresholdsBounded s) :
    SweepThresholdsBounded t :=
  (CapStep.epoch ok).1.bounded caps capped bounded

/-- One slot keeps each sweep threshold at most `MAX_EFFECTIVE_BALANCE_PQ`.

The effective balances before it must be within their bounds. -/
theorem advanceSlot_sweepThresholdsBounded {f : Fork} {s t : BeaconState preset f}
    (caps : CapOrder preset) (ok : advanceSlot config checks s = .ok t)
    (capped : EffectiveBalancesCapped s) (bounded : SweepThresholdsBounded s) :
    SweepThresholdsBounded t :=
  (CapStep.slot ok).1.bounded caps capped bounded

/-- A block keeps each sweep threshold at most `MAX_EFFECTIVE_BALANCE_PQ`.

The effective balances before it must be within their bounds. -/
theorem processBlock_sweepThresholdsBounded {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (caps : CapOrder preset)
    (ok : processBlock config checks engine s block = .ok t)
    (capped : EffectiveBalancesCapped s) (bounded : SweepThresholdsBounded s) :
    SweepThresholdsBounded t :=
  (CapStep.block caps ok).1.bounded caps capped bounded

/-- An upgrade keeps each sweep threshold at most `MAX_EFFECTIVE_BALANCE_PQ`.

The effective balances before it must be within their bounds. -/
theorem upgradeNext_sweepThresholdsBounded {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}} (caps : CapOrder preset)
    (ok : upgradeNext config checks s = .ok t) (capped : EffectiveBalancesCapped s.state)
    (bounded : SweepThresholdsBounded s.state) : SweepThresholdsBounded t.val.state :=
  CapStep.upgrade_bounded caps ok capped bounded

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

/-- From PQ, a run keeps every sweep threshold at least `MIN_ACTIVATION_BALANCE`.

From PQ no upgrade is due, so no registration premise is needed. -/
theorem Run.sweepThresholdsFloored_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (caps : CapOrder preset) (pq : .pq ≤ x.fork)
    (floored : SweepThresholdsFloored x.state) : SweepThresholdsFloored y.state :=
  (CapStep.run run caps fun _ _ before => absurd pq (Nat.not_le_of_lt before)).1.floored caps
    floored

/-- From PQ, an existing validator's own cap does not fall along a run.

No upgrade is due from PQ, so each slot and each block keeps the fork.

At the upgrade to PQ the cap can fall: a registration's sweep threshold sets it.

The start's sweep thresholds must be at least `MIN_ACTIVATION_BALANCE`.

A switch to compounding credentials raises a cap of that much to the threshold. -/
theorem Run.withdrawalMax_mono_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (caps : CapOrder preset) (pq : .pq ≤ x.fork)
    (floored : SweepThresholdsFloored x.state)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v) :
    ∃ w, y.state.validators.data[i]? = some w ∧
      withdrawalMaxEffectiveBalance preset x.fork v ≤
        withdrawalMaxEffectiveBalance preset y.fork w := by
  induction run with
  | nil => exact ⟨v, found, UInt64.le_refl _⟩
  | @snoc m e pre step ih =>
    obtain ⟨u, atM, le⟩ := ih
    have mPq : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    -- From PQ no registration premise is needed, and the run keeps the floor.
    have mFloored : SweepThresholdsFloored m.state :=
      pre.sweepThresholdsFloored_of_pq caps pq floored
    cases step with
    | slot ok =>
      obtain ⟨f, t⟩ := m
      simp only [advanceSlotAcross, bind_ok_iff] at ok
      obtain ⟨state, adv, up⟩ := ok
      -- From PQ no upgrade is due.
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨f, state⟩) mPq up
      obtain ⟨w, atW, rise⟩ := withdrawalMaxEffectiveBalance_advanceSlot caps mFloored adv i u atM
      exact ⟨w, atW, UInt64.le_trans le rise⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨w, atW, rise⟩ :=
        withdrawalMaxEffectiveBalance_processBlock caps mFloored blockRun.processedOk i u atM
      exact ⟨w, atW, UInt64.le_trans le rise⟩

/-- **From PQ every validator's effective balance is at most its own cap.**

With compounding credentials the own cap is the sweep threshold (pq/beacon-chain.md:1265–1273).

So for them this is `effective_balance ≤ sweep_threshold`, at spec 60f972c2b.

It holds at every PQ state of a run from genesis, for every validator, exited or not. -/
def EffectiveWithinThreshold (preset : Preset) (config : Config) (checks : SignatureChecks) :
    Prop :=
  ∀ {g x : ForkedBeaconState preset}, Run config checks g x → Genesis config checks g →
    CapOrder preset → .pq ≤ x.fork → ∀ v ∈ x.state.validators.data,
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset x.fork v

/-- Every validator stays within its own cap from PQ, so a compounding one within its threshold.

The upgrade raises each registered threshold to the effective balance.

Every other validator takes the default threshold, `MAX_EFFECTIVE_BALANCE_ELECTRA`.

No later step raises an effective balance above its cap.

A switch to compounding credentials raises the cap from `MIN_ACTIVATION_BALANCE` to a threshold.

That threshold stays at least `MIN_ACTIVATION_BALANCE`. -/
theorem effectiveWithinThreshold : EffectiveWithinThreshold preset config checks := by
  intro g x run genesis caps pq
  refine (CapStep.run_of_genesis run genesis caps).1.own caps
    (fun v member => UInt64.le_trans (genesis.effectiveBalance_capped v member)
      (withdrawalMaxEffectiveBalance_le_capBoundAt v)) ?_ ?_ pq
  all_goals
    intro early
    rw [genesis.phase0] at early
    exact absurd early (by decide)

/-- At a PQ state reached from genesis, a validator that has not exited is within its own cap.

A validator has not exited when it has no exit epoch, or its exit epoch is after the current epoch.

The exited validators are left out.

At spec d6491af02 an unregistered 0x02 validator keeps an effective balance above its stored cap.

`effectiveWithinOwnCap` proves it on presets whose caps are whole numbers of increments. -/
def EffectiveWithinOwnCap (preset : Preset) (config : Config) (checks : SignatureChecks) : Prop :=
  ∀ {g x : ForkedBeaconState preset}, Run config checks g x → Genesis config checks g →
    CapOrder preset → .pq ≤ x.fork → ∀ v ∈ x.state.validators.data,
      (v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch x.state < v.exitEpoch) →
      v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset x.fork v

-- The binder keeps its name `aligned`, unused, so that callers can pass `(aligned := h)`.
set_option linter.unusedVariables false in
/-- Validators that have not exited stay within their own cap from PQ (pq-orbit-swarm task 370).

It follows from `effectiveWithinThreshold`, which needs no alignment.

The premise `aligned` is unused, and is kept only so that existing callers still compile. -/
theorem effectiveWithinOwnCap (aligned : MaxEffectiveBalancesAligned preset) :
    EffectiveWithinOwnCap preset config checks := fun run genesis caps pq v member _ =>
  effectiveWithinThreshold run genesis caps pq v member

end EthLib.Consensus
