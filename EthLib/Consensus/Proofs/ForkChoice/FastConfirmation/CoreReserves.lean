module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
public import EthLib.Consensus.Proofs.Transition.CoreEntryBound
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Transition.ActiveKept
import Batteries.Data.UInt

/-!
# Proofs: the core run reserves of the near window, from a run from genesis

From PQ the near window charges three reserves at each update input (`UpdateInputWithin`).

They are the opening `core_entry_balance`, the core entry churn and the departed core stake.

A source that a run from genesis reaches meets each of them at a fixed bound:
- the opening balance is at most `3 * MAX_EFFECTIVE_BALANCE_IZAR`;
- the churn is at most `coreEntryChurnCap`, read at a set of `CORE_SIZE + ORBIT_SIZE` at the cap;
- the departed stake is at most a full core, `CORE_SIZE` times `MAX_EFFECTIVE_BALANCE_IZAR`.

From pq-orbit 5f07d0fe8 the update keeps less than a waiting entrant's cost.

That cost is an effective balance, plus twice another for a displacement.

In a leak the update keeps the budget unchanged.

The departed bound is the whole core, since one block can slash many core validators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Internal

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The core entry budget along a run -/

/-- One step keeps the core entry budget below `3 * MAX_EFFECTIVE_BALANCE_IZAR`, or at 0.

The effective balances of the state before the step must be within their caps.

From Izar its stored maxima must be within Izar's cap, which the step reads (`stored`).

The upgrade to PQ writes a zero budget. -/
theorem Step.coreEntryWithin (caps : CapOrder preset) {x y : ForkedBeaconState preset}
    (step : Step config checks x y)
    (stored : .izar ≤ x.fork → ∀ v ∈ x.state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (capped : EffectiveBalancesCapped x.state)
    (within : CoreEntryWithin x.state) : CoreEntryWithin y.state := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact .of_lt (Nat.lt_of_not_le late) _
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact CoreEntryWithin.of_advanceSlot caps advancedOk stored capped within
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
            exact .inr (upgradeToIzar1880_coreEntryWithin ok)
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | held
      · exact absurd late (Nat.not_le_of_lt before)
      · exact held
    | block => exact absurd late early

/-- A run from genesis keeps the core entry budget below three Electra caps, or at 0.

A run that reaches Izar needs Izar's cap to be at least Electra's (`order`).

The step then reads stored maxima that Izar's cap bounds, and that bound needs `order`. -/
theorem Run.coreEntryWithin (caps : CapOrder preset) {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (order : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (run : Run config checks g x) :
    CoreEntryWithin x.state := by
  induction run with
  | nil => exact .of_lt (by rw [genesis.phase0]; decide) _
  | @snoc a b pre step held =>
    have orderA : .izar ≤ a.fork → preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤
        preset.MAX_EFFECTIVE_BALANCE_IZAR :=
      fun izar => order (Nat.le_trans izar step.chainStep.fork_le)
    exact step.coreEntryWithin caps (pre.shaped genesis caps orderA).storedBound
      (pre.effectiveBalance_le_capBoundAt genesis caps orderA) (held orderA)

end EthLib.Consensus

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Internal

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The update inputs of a source reached from genesis -/

/-- An update input of a source that a run from genesis reaches has capped effective balances. -/
theorem UpdateInputWithin.capped (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (order : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {source update : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩)
    (input : UpdateInputWithin config checks source update) : EffectiveBalancesCapped update := by
  obtain ⟨state, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  have capped : EffectiveBalancesCapped state :=
    (pre.append run).effectiveBalance_le_capBoundAt genesis caps order
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  -- Caching the slot keeps the registry.
  have cappedCached : EffectiveBalancesCapped slotRun.cached := by
    rw [cachedEq]
    exact capped
  have storedCached : .izar ≤ fork → ∀ v ∈ slotRun.cached.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
    rw [cachedEq]
    exact ((pre.append run).shaped genesis caps order).storedBound
  exact (CapStep.epochTrace head).capped storedCached cappedCached

/-- An update input of a source reached from genesis opens with a budget below three PQ caps, or 0.

The stages before the update keep the budget that the slot started with. -/
theorem UpdateInputWithin.coreEntryWithin (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (order : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {source update : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩)
    (input : UpdateInputWithin config checks source update) : CoreEntryWithin update := by
  obtain ⟨state, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  have within : CoreEntryWithin state := (pre.append run).coreEntryWithin caps genesis order
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have kept : CoreKept slotRun.cached update := coreKept_epochTrace (by decide) head
  intro pq
  rw [show update.coreEntryBalance = _ from kept, cachedEq]
  exact within pq

/-- From PQ, a validator of a state with capped balances weighs at most the PQ cap. -/
theorem balanceAt_le_pq (caps : CapOrder preset) (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (capped : EffectiveBalancesCapped state) (index : ℕ) :
    balanceAt state index ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  cases found : state.validators.data[index]? with
  | none => simp [balanceAt, found]
  | some validator =>
    have top := (UInt64.le_iff_toNat_le.mp (capped validator (Array.mem_of_getElem? found))).trans
      (UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt caps fork validator))
    simpa only [balanceAt, found, Option.map_some, Option.getD_some, capMaxAt_of_pq pq,
      ↓reduceIte] using top

/-! ## The three producers -/

/-- `RunCoreOpeningWithin` at three Electra caps, for a source reached from genesis.
-/
theorem runCoreOpeningWithin_of_run (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (order : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {source : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩) :
    RunCoreOpeningWithin config checks source (3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) :=
  fun _ input pq => (input.coreEntryWithin caps genesis order pre).le pq

/-- The core entry churn of a set of `CORE_SIZE + ORBIT_SIZE` members at the PQ cap.

From pq-orbit 5f07d0fe8 `get_core_entry_churn_limit` is the exit churn.

That is the larger of `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA` and a share of the total active balance.

The share divides by `CHURN_LIMIT_QUOTIENT_GLOAS`, and rounds down to an increment.

This cap does not round, so it is an upper bound on that churn, not always equal to it.

The total reads the attesting set of the current epoch, and is at least one increment. -/
abbrev coreEntryChurnCap (config : Config) (preset : Preset) : ℕ :=
  max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) /
      config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat)

/-- From PQ, `RunCoreChurnWithin` at `coreEntryChurnCap`, for a source reached from genesis.

Before PQ the churn reads every active validator, and no bound of this form holds. -/
theorem runCoreChurnWithin_of_run (caps : CapOrder preset) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (order : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {source : BeaconState preset fork} (pre : Run config checks g ⟨fork, source⟩) :
    RunCoreChurnWithin config checks source (coreEntryChurnCap config preset) := by
  intro update input limit computed
  have sized := input.sized (pre.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide))
  have capped := input.capped caps genesis order pre
  -- The churn is the exit churn: the total active balance over the quotient, rounded.
  obtain ⟨total, totalOk, -, rounded⟩ := getExitChurnLimit_ok_iff.mp computed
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
      simp [AttestingSet.members_eq_mergeSort, List.length_mergeSort]
    have := sized pq _ _ readOk
    have := List.toFinset_card_le attestingSet.members
    omega
  have weight : stake (fun index => balanceAt update index.toNat) attestingSet.members.toFinset ≤
      (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
    (Finset.sum_le_card_nsmul _ _ _ fun index _ => balanceAt_le_pq caps pq capped index.toNat).trans
      (Nat.mul_le_mul_right _ count)
  have totalLe : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) := by
    rw [totalEq]
    exact max_le_max (Nat.le_refl _) weight
  -- Rounding down to an increment keeps the order.
  rw [toNat_roundToIncrement rounded, coreEntryChurnCap, UInt64.toNat_max, UInt64.toNat_div]
  refine (Nat.sub_le _ _).trans (max_le_max (Nat.le_refl _) ?_)
  exact Nat.div_le_div_right totalLe

/-- `RunCoreDepartedWithin` at a full core's stake, for a source reached from genesis.

A full core weighs `CORE_SIZE` times `MAX_EFFECTIVE_BALANCE_IZAR`.

The departed validators are members of the core that the update reads.

That core has at most `CORE_SIZE` members. -/
theorem runCoreDepartedWithin_of_run
    -- The caps of the preset are in order.
    (caps : CapOrder preset) {g : ForkedBeaconState preset}
    -- The run from genesis starts at `g`.
    (genesis : Genesis config checks g)
    -- The largest effective balance does not fall at Izar.
    (order : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {source : BeaconState preset fork} {J : Set ValidatorIndex}
    -- It reaches the source.
    (pre : Run config checks g ⟨fork, source⟩) :
    -- Each update of a run from the source loses at most a full core.
    RunCoreDepartedWithin config checks J source
      (config.CORE_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) := by
  intro update input _ pq previous readOk
  have sized := input.sized (pre.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide))
  have capped := input.capped caps genesis order pre
  have count : (previous.core.data.toList.toFinset.filter
      (leftCandidates update (getCurrentEpoch update + 2) · = true)).card ≤
        config.CORE_SIZE.toNat := by
    have := Finset.card_filter_le previous.core.data.toList.toFinset
      (leftCandidates update (getCurrentEpoch update + 2) · = true)
    have := List.toFinset_card_le previous.core.data.toList
    have := (sized pq _ _ readOk).1
    simp only [Array.length_toList] at *
    omega
  refine (Finset.sum_le_card_nsmul _ _ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    fun index _ => ?_).trans (Nat.mul_le_mul_right _ count)
  rw [effectiveBalanceNat_eq_balanceAt]
  exact balanceAt_le_pq caps pq capped index.toNat

end EthLib.Consensus.Models.Network
