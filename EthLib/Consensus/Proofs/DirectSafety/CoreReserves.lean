module

public import EthLib.Consensus.Proofs.DirectSafety.CoreSafety
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
public import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.CoreEntryBound
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.FfgStake

/-!
# Proofs: producers for two reserves of the PQ drift bound

`accountable_safety_pq` takes five run reserves (r1015 §4c).

Two of them are bounds of the transition alone, which this file proves on runs from genesis.

The core entry budget stays within `MAX_EFFECTIVE_BALANCE_PQ`.

The core entry churn is at most `churnPq`.

From PQ the total active balance counts the members of one attesting set.

So the set sizes and the effective-balance cap bound it.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- The core entry churn bound from PQ.

The total active balance is at most `(CORE_SIZE + ORBIT_SIZE) · MAX_EFFECTIVE_BALANCE_PQ`.

It is also at least one increment.

The churn divides it by the consolidation quotient, rounds down to an increment, and halves it. -/
def churnPq (preset : Preset) (config : Config) : ℕ :=
  let total := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat)
  let share := total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat
  (share - share % preset.EFFECTIVE_BALANCE_INCREMENT.toNat) / 2

/-- On mainnet the core entry churn bound is 512 ETH per epoch.

The total is 8,192 seats at 8,192 ETH, and a quotient of `2^16` gives 1,024 ETH.

That is already whole, and half of it is 512 ETH. -/
theorem churnPq_mainnet : churnPq Preset.mainnet Config.mainnet = 512 * 10 ^ 9 := by decide

/-- A set of indices weighs at most its size times a cap on each weight. -/
theorem stake_le_card_mul {w : ValidatorIndex → ℕ} {cap : ℕ} (capped : ∀ v, w v ≤ cap)
    (S : Finset ValidatorIndex) : stake w S ≤ S.card * cap := by
  unfold stake
  simpa using Finset.sum_le_card_nsmul S w cap fun v _ => capped v

/-- Rounding down to a multiple keeps the order. -/
theorem sub_mod_le_sub_mod {a b n : ℕ} (le : a ≤ b) : a - a % n ≤ b - b % n := by
  have left := Nat.div_add_mod a n
  have right := Nat.div_add_mod b n
  have scaled := Nat.mul_le_mul_left n (Nat.div_le_div_right (c := n) le)
  omega

/-- From PQ, the core entry churn is at most `churnPq`.

The state's attesting sets must be within their sizes.

Its effective balances must be within the PQ maximum. -/
theorem getCoreEntryChurnLimit_le_churnPq {config : Config} (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (sized : AttestingSetsSized config state)
    (capped : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    {limit : Gwei} (computed : getCoreEntryChurnLimit config state = .ok limit) :
    limit.toNat ≤ churnPq preset config := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  unfold getCoreEntryChurnLimit getConsolidationChurnLimit at computed
  simp only [gloas, ↓reduceIte, liftArith, bind_ok_iff, mapError_ok_iff, Uint64.divChecked_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨churn, ⟨total, totalOk, share, ⟨-, shareEq⟩, rfl⟩, rfl⟩ := computed
  -- From PQ the total reads the members of the current attesting set.
  obtain ⟨indices, checked, summed⟩ := bind_ok_iff.mp totalOk
  rw [getActiveValidatorIndicesChecked, dite_eq_left pq] at checked
  obtain ⟨set, setOk, members⟩ := bind_ok_iff.mp checked
  simp only [pure, Except.pure, Except.ok.injEq] at members
  subst members
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp summed
  have sizes := sized pq _ set setOk
  -- At most `CORE_SIZE + ORBIT_SIZE` members, each at most the PQ maximum.
  have card : set.members.toFinset.card ≤ config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat := by
    refine (List.toFinset_card_le _).trans ?_
    simp only [AttestingSet.members, List.length_mergeSort, List.length_append,
      Array.length_toList]
    omega
  have each (v : ValidatorIndex) : balanceAt state v.toNat ≤
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
    unfold balanceAt
    cases found : state.validators.data[v.toNat]? with
    | none => simp
    | some validator =>
      simpa using UInt64.le_iff_toNat_le.mp (capped validator (Array.mem_of_getElem? found))
  have weight := stake_le_card_mul each set.members.toFinset
  have bounded : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
        preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) := by
    rw [totalEq]
    exact max_le_max (Nat.le_refl _) (weight.trans (Nat.mul_le_mul_right _ card))
  -- Dividing, rounding down to an increment and halving keep the order.
  have divided := Nat.div_le_div_right (c := config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat)
    bounded
  rw [← shareEq] at divided
  rw [UInt64.toNat_div, toNat_roundToIncrement]
  unfold churnPq
  dsimp only
  exact Nat.div_le_div_right (sub_mod_le_sub_mod divided)

/-! ## The reserves on runs from genesis -/

/-- A run from a genesis built from deposits keeps the core entry budget within the PQ maximum.

Each slot needs the effective balances within their caps, which a run from genesis gives. -/
theorem _root_.EthLib.Consensus.Run.coreEntryWithin {config : Config} {checks : SignatureChecks}
    {g y : ForkedBeaconState preset} (run : Run config checks g y)
    (genesis : Genesis config checks g) (caps : CapOrder preset) : CoreEntryWithin y.state := by
  induction run with
  | nil => exact .of_lt (Nat.lt_of_lt_of_le genesis.before (by decide)) _
  | @snoc middle last pre step ih =>
    by_cases late : Fork.pq ≤ last.fork
    case neg => exact .of_lt (Nat.lt_of_not_le late) _
    cases step with
    | block engine signed due computed =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      rw [same]
      exact .of_processBlock blockRun.processedOk ih
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      by_cases early : Fork.pq ≤ middle.fork
      · obtain rfl := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) early upgraded
        exact .of_advanceSlot caps advancedOk (pre.effectiveBalance_le_capBoundAt genesis caps) ih
      · have reached := processUpgrades_induction
          (property := fun u : ForkedBeaconState preset => u.fork < .pq ∨ CoreEntryWithin u.state)
          (fun {pre post} _ stepOk => by
            by_cases crossed : Fork.pq ≤ post.val.fork
            · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
              rw [reached]
              exact .inr (upgradeToPq_coreEntryWithin ok)
            · exact .inl (Nat.lt_of_not_le crossed))
          (forked := ⟨middle.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
        rcases reached with before | held
        · exact absurd late (Nat.not_le_of_lt before)
        · exact held

/-- Before the attesting-set update, an update input keeps the slot's budget and sets.

Its effective balances are within their caps, from a state whose balances are. -/
theorem UpdateInputUpTo.reads {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} (slotRun : AdvanceSlotRun config checks state)
    {update : BeaconState preset fork}
    (head : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update)
    (capped : EffectiveBalancesCapped state) :
    update.coreEntryBalance = state.coreEntryBalance ∧ SetsKept state update ∧
      EffectiveBalancesCapped update := by
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cachedBudget : slotRun.cached.coreEntryBalance = state.coreEntryBalance := by
    rw [cachedEq]
  have cachedSets : SetsKept state slotRun.cached := by rw [cachedEq]; exact .of_eq
  have cachedCapped : EffectiveBalancesCapped slotRun.cached := by rw [cachedEq]; exact capped
  have headSets : SetsKept slotRun.cached update :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have headBudget : CoreKept slotRun.cached update := coreKept_epochTrace (by decide) head
  exact ⟨headBudget.trans cachedBudget, cachedSets.trans headSets,
    (Internal.CapStep.epochTrace head).capped cachedCapped⟩

/-- **The opening reserve on runs from genesis.**

Take a source that a run from genesis reaches.

Each update input opens with at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
theorem Run.coreOpeningUpTo {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {source : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, source⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (high : ℕ) :
    RunCoreOpeningUpTo config checks source high preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  intro update input pq
  obtain ⟨state, slotRun, next, ⟨run⟩, -, -, head, -⟩ := input
  have whole := shared.append run
  have capped : EffectiveBalancesCapped state := whole.effectiveBalance_le_capBoundAt genesis caps
  obtain ⟨budget, -, -⟩ := UpdateInputUpTo.reads slotRun head capped
  rw [budget]
  exact whole.coreEntryWithin genesis caps pq

/-- **The churn reserve on runs from genesis.**

Take a source at PQ that a run from genesis reaches.

Each update input's core entry churn is at most `churnPq`. -/
theorem Run.coreChurnUpTo {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {source : BeaconState preset fork} (pq : .pq ≤ fork)
    (shared : Run config checks g ⟨fork, source⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (high : ℕ) :
    RunCoreChurnUpTo config checks source high (churnPq preset config) := by
  intro update input limit computed
  obtain ⟨state, slotRun, next, ⟨run⟩, -, -, head, -⟩ := input
  have whole := shared.append run
  have capped : EffectiveBalancesCapped state := whole.effectiveBalance_le_capBoundAt genesis caps
  obtain ⟨-, sets, cappedUpdate⟩ := UpdateInputUpTo.reads slotRun head capped
  have sized : AttestingSetsSized config update :=
    (whole.attestingSetsSized_of_lt (Nat.lt_of_lt_of_le genesis.before (by decide))).of_kept sets
  refine getCoreEntryChurnLimit_le_churnPq pq sized (fun v member => ?_) computed
  have top := UInt64.le_trans (cappedUpdate v member) (capBoundAt_le_capMaxAt caps fork v)
  simpa only [capMaxAt, pq, ↓reduceIte] using top

end EthLib.Consensus.Models.Network

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The window's reserves on a run from genesis, with the opening and the churn produced.

The departed shares, the falls and the rises stay premises. -/
theorem CoreWindowReserves.of_run {g : ForkedBeaconState preset} {fork : Fork}
    {x : BeaconState preset fork} (pq : .pq ≤ fork) (shared : Run config checks g ⟨fork, x⟩)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    {high dmax fall rise : ℕ} {departed : ℕ → ℕ}
    (departs : RunCoreDepartedUpTo config checks x high departed)
    (bounded : ∀ e, (getCurrentEpoch x).toNat ≤ e → e < high → departed e ≤ dmax)
    (fallsIn : ∃ fallOf, RunKeyFallUpTo config checks x high fallOf ∧
      RunKeyFallReachedUpTo config checks x high fallOf ∧
      KeyMassOn (· ∈ sourceCore x) fallOf fall)
    (rises : ∃ riseOf, RunKeyRiseUpTo config checks x high riseOf ∧
      KeyMassOn (fun v => ∃ y, ReachedUpTo config checks x y high ∧ CoreKeyAt y v) riseOf rise) :
    CoreWindowReserves config checks pq x high preset.MAX_EFFECTIVE_BALANCE_PQ.toNat
      (churnPq preset config) dmax fall rise departed :=
  ⟨shared.coreEntryWithin genesis caps pq,
    Models.Network.Run.coreOpeningUpTo shared genesis caps high,
    Models.Network.Run.coreChurnUpTo pq shared genesis caps high, departs, bounded, fallsIn, rises⟩

/-- **Direct accountable safety from PQ, with the opening and the churn produced.**

It is `accountable_safety_pq` on a run from genesis, for a preset that orders its caps.

The core entry budget is at most `MAX_EFFECTIVE_BALANCE_PQ`, and the churn at most `churnPq`.

The departed shares, the falls and the rises stay premises. -/
theorem accountable_safety_pq_of_run {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g) (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ x.fork)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (nextFits : (getCurrentEpoch x.state).toNat + 1 < 2 ^ 64)
    {dmax fall rise : ℕ} {departed : ℕ → ℕ}
    (departs : RunCoreDepartedUpTo config checks x.state
      b.state.finalizedCheckpoint.epoch.toNat departed)
    (bounded : ∀ e, (getCurrentEpoch x.state).toNat ≤ e →
      e < b.state.finalizedCheckpoint.epoch.toNat → departed e ≤ dmax)
    (fallsIn : ∃ fallOf,
      RunKeyFallUpTo config checks x.state b.state.finalizedCheckpoint.epoch.toNat fallOf ∧
      RunKeyFallReachedUpTo config checks x.state b.state.finalizedCheckpoint.epoch.toNat fallOf ∧
      KeyMassOn (· ∈ sourceCore x.state) fallOf fall)
    (rises : ∃ riseOf,
      RunKeyRiseUpTo config checks x.state b.state.finalizedCheckpoint.epoch.toNat riseOf ∧
      KeyMassOn (fun v => ∃ y, ReachedUpTo config checks x.state y
        b.state.finalizedCheckpoint.epoch.toNat ∧ CoreKeyAt y v) riseOf rise) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * driftPq x.state b.state.finalizedCheckpoint.epoch.toNat
            preset.MAX_EFFECTIVE_BALANCE_PQ.toNat (churnPq preset config) dmax fall rise departed ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) :=
  accountable_safety_pq shared left right parameters genesis lookahead three pq enoughA enoughB
    ordered conflict start nextFits
    (CoreWindowReserves.of_run pq shared genesis caps departs bounded fallsIn rises)

end EthLib.Consensus.DirectSafety
