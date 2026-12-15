module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
public import EthLib.Consensus.Proofs.Transition.CoreEntryBound
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: the core run reserves of the near window, from a run from genesis

From PQ the near window charges three reserves at each update input (`UpdateInputWithin`).

They are the opening `core_entry_balance`, the core entry churn and the departed core stake.

A source that a run from genesis reaches meets each of them at a fixed bound:
- the opening balance is at most `MAX_EFFECTIVE_BALANCE_PQ`;
- the churn is at most `coreEntryChurnCap`, read at a set of `CORE_SIZE + ORBIT_SIZE` at the cap;
- the departed stake is at most a full core, `CORE_SIZE` times `MAX_EFFECTIVE_BALANCE_PQ`.

The update keeps less than a waiting entrant's effective balance, or at most the cap in a leak.

The departed bound is the whole core, since one block can slash many core validators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Internal

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The core entry budget along a run -/

/-- One step keeps the core entry budget within `MAX_EFFECTIVE_BALANCE_PQ`.

The effective balances of the state before the step must be within their caps.

The upgrade to PQ writes a zero budget. -/
theorem Step.coreEntryWithin (caps : CapOrder preset) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (capped : EffectiveBalancesCapped x.state)
    (thresholds : SweepThresholdsBounded x.state) (within : CoreEntryWithin x.state) :
    CoreEntryWithin y.state := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact .of_lt (Nat.lt_of_not_le late) _
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact CoreEntryWithin.of_advanceSlot caps advancedOk capped thresholds within
    | block engine signed due computed =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      rw [same]
      exact CoreEntryWithin.of_processBlock blockRun.processedOk within
  · cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ CoreEntryWithin u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (upgradeToPq_coreEntryWithin ok)
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | held
      · exact absurd late (Nat.not_le_of_lt before)
      · exact held
    | block => exact absurd late early

/-- A run from genesis keeps the core entry budget within `MAX_EFFECTIVE_BALANCE_PQ`. -/
theorem Run.coreEntryWithin (caps : CapOrder preset) {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) :
    CoreEntryWithin x.state := by
  induction run with
  | nil => exact .of_lt (by rw [genesis.phase0]; decide) _
  | snoc pre step held =>
    exact step.coreEntryWithin caps (pre.effectiveBalance_le_capBoundAt genesis caps)
      (pre.sweepThresholdsBounded genesis caps) held

end EthLib.Consensus

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Internal

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The update inputs of a source reached from genesis -/

/-- An update input of a source that a run from genesis reaches has capped effective balances. -/
theorem UpdateInputWithin.capped (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {source update : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩)
    (input : UpdateInputWithin config checks source update) : EffectiveBalancesCapped update := by
  obtain ⟨state, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  have capped : EffectiveBalancesCapped state :=
    (pre.append run).effectiveBalance_le_capBoundAt genesis caps
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  -- Caching the slot keeps the registry.
  have cappedCached : EffectiveBalancesCapped slotRun.cached := by
    rw [cachedEq]
    exact capped
  exact (CapStep.epochTrace head).capped cappedCached

/-- An update input of a source that a run from genesis reaches has bounded sweep thresholds. -/
theorem UpdateInputWithin.bounded (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {source update : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩)
    (input : UpdateInputWithin config checks source update) : SweepThresholdsBounded update := by
  obtain ⟨state, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  have capped : EffectiveBalancesCapped state :=
    (pre.append run).effectiveBalance_le_capBoundAt genesis caps
  have bounded : SweepThresholdsBounded state :=
    (pre.append run).sweepThresholdsBounded genesis caps
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  -- Caching the slot keeps the registry.
  have cappedCached : EffectiveBalancesCapped slotRun.cached := by
    rw [cachedEq]
    exact capped
  have boundedCached : SweepThresholdsBounded slotRun.cached := by
    rw [cachedEq]
    exact bounded
  exact (CapStep.epochTrace head).bounded caps cappedCached boundedCached

/-- An update input of a source reached from genesis opens with a budget within the PQ cap.

The stages before the update keep the budget that the slot started with. -/
theorem UpdateInputWithin.coreEntryWithin (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {source update : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩)
    (input : UpdateInputWithin config checks source update) : CoreEntryWithin update := by
  obtain ⟨state, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  have within : CoreEntryWithin state := (pre.append run).coreEntryWithin caps genesis
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have kept : CoreKept slotRun.cached update := coreKept_epochTrace (by decide) head
  intro pq
  rw [show update.coreEntryBalance = _ from kept, cachedEq]
  exact within pq

/-- From PQ, a validator of a state with capped balances weighs at most the PQ cap. -/
theorem balanceAt_le_pq (caps : CapOrder preset) (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (capped : EffectiveBalancesCapped state)
    (thresholds : SweepThresholdsBounded state) (index : ℕ) :
    balanceAt state index ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  cases found : state.validators.data[index]? with
  | none => simp [balanceAt, found]
  | some validator =>
    have top := (UInt64.le_iff_toNat_le.mp (capped validator (Array.mem_of_getElem? found))).trans
      (UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt_of_mem caps thresholds
        (Array.mem_of_getElem? found)))
    simpa only [balanceAt, found, Option.map_some, Option.getD_some, capMaxAt, pq,
      ↓reduceIte] using top

/-! ## The three producers -/

/-- `RunCoreOpeningWithin` at `MAX_EFFECTIVE_BALANCE_PQ`, for a source reached from genesis. -/
theorem runCoreOpeningWithin_of_run (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {source : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩) :
    RunCoreOpeningWithin config checks source preset.MAX_EFFECTIVE_BALANCE_PQ.toNat :=
  fun _ input pq => input.coreEntryWithin caps genesis pre pq

/-- The core entry churn of a set of `CORE_SIZE + ORBIT_SIZE` members at the PQ cap.

From PQ `get_core_entry_churn_limit` is half the consolidation churn.

That churn is the total active balance over `CONSOLIDATION_CHURN_LIMIT_QUOTIENT`, rounded down.

The total reads the attesting set of the current epoch, and is at least one increment. -/
abbrev coreEntryChurnCap (config : Config) (preset : Preset) : ℕ :=
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) /
    config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat / 2

/-- From PQ, `RunCoreChurnWithin` at `coreEntryChurnCap`, for a source reached from genesis.

Before PQ the churn reads every active validator, and no bound of this form holds. -/
theorem runCoreChurnWithin_of_run (caps : CapOrder preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {source : BeaconState preset fork} (pre : Run config checks g ⟨fork, source⟩) :
    RunCoreChurnWithin config checks source (coreEntryChurnCap config preset) := by
  intro update input limit computed
  have sized := input.sized (pre.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide))
  have capped := input.capped caps genesis pre
  have thresholds := input.bounded caps genesis pre
  have glamsterdam : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  -- The churn is half the consolidation churn.
  simp only [getCoreEntryChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨consolidation, consolidationOk, rfl⟩ := computed
  -- From Gloas the consolidation churn is the total active balance over the quotient, rounded.
  simp only [getConsolidationChurnLimit, glamsterdam, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at consolidationOk
  obtain ⟨total, totalOk, share, shareOk, rfl⟩ := consolidationOk
  have shareEq := (divChecked_ok_iff.mp (mapError_ok_iff.mp shareOk)).2
  -- From PQ the total active balance reads the attesting set of the current epoch.
  obtain ⟨indices, checked, totalOk⟩ := bind_ok_iff.mp totalOk
  simp only [getActiveValidatorIndicesChecked, pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at checked
  obtain ⟨attestingSet, readOk, rfl⟩ := checked
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  -- The set has at most `CORE_SIZE + ORBIT_SIZE` members, each weighing at most the PQ cap.
  have count : attestingSet.members.toFinset.card ≤
      config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat := by
    have length : attestingSet.members.length =
        attestingSet.core.data.size + attestingSet.orbit.data.size := by
      simp [AttestingSet.members, List.length_mergeSort]
    have := sized pq _ _ readOk
    have := List.toFinset_card_le attestingSet.members
    omega
  have weight : stake (fun index => balanceAt update index.toNat) attestingSet.members.toFinset ≤
      (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat :=
    (Finset.sum_le_card_nsmul _ _ _ fun index _ =>
      balanceAt_le_pq caps pq capped thresholds index.toNat).trans
      (Nat.mul_le_mul_right _ count)
  have totalLe : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
        preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) := by
    rw [totalEq]
    exact max_le_max (Nat.le_refl _) weight
  -- Rounding down to an increment and halving keep the order.
  have rounded := toNat_roundToIncrement preset share
  rw [UInt64.toNat_div, coreEntryChurnCap]
  have halfTwo : (2 : UInt64).toNat = 2 := rfl
  rw [halfTwo]
  refine Nat.div_le_div_right ?_
  rw [rounded]
  refine (Nat.sub_le _ _).trans ?_
  rw [shareEq]
  exact Nat.div_le_div_right totalLe

/-- `RunCoreDepartedWithin` at a full core's stake, for a source reached from genesis.

A full core weighs `CORE_SIZE` times `MAX_EFFECTIVE_BALANCE_PQ`.

The departed validators are members of the core that the update reads.

That core has at most `CORE_SIZE` members. -/
theorem runCoreDepartedWithin_of_run (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {source : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩) :
    RunCoreDepartedWithin config checks source
      (config.CORE_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) := by
  intro update input pq previous readOk
  have sized := input.sized (pre.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide))
  have capped := input.capped caps genesis pre
  have thresholds := input.bounded caps genesis pre
  have count : (previous.core.data.toList.toFinset.filter
      (leftCandidates update (getCurrentEpoch update + 2) · = true)).card ≤
        config.CORE_SIZE.toNat := by
    have := Finset.card_filter_le previous.core.data.toList.toFinset
      (leftCandidates update (getCurrentEpoch update + 2) · = true)
    have := List.toFinset_card_le previous.core.data.toList
    have := (sized pq _ _ readOk).1
    simp only [Array.length_toList] at *
    omega
  refine (Finset.sum_le_card_nsmul _ _ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat
    fun index _ => ?_).trans (Nat.mul_le_mul_right _ count)
  rw [effectiveBalanceNat_eq_balanceAt]
  exact balanceAt_le_pq caps pq capped thresholds index.toNat

end EthLib.Consensus.Models.Network
