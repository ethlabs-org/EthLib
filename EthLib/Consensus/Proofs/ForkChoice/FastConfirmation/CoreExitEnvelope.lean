module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreReserves
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPostBookings
import EthLib.Consensus.Proofs.StakeFall.ExitedCap
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.BlockCredits
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.ChainRoots
import Batteries.Data.UInt

/-!
# The split core's scheduled departures

PQ `compute_core_indices_and_update_churn` weighs a departure at the update.

A consolidation can raise that weight after the exit was booked.

Charge each exiting member of the split core its PQ cap instead.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- From Izar the bound on an effective balance is the same for every validator. -/
private theorem capBoundAt_eq_of_izar (izar : .izar ≤ fork) (a b : Validator) :
    capBoundAt preset fork a = capBoundAt preset fork b := by
  simp only [capBoundAt, izar, ↓reduceIte]

/-- At PQ a validator with a scheduled exit keeps its effective-balance bound.

From Izar the bound is the same for every validator, so the validator only has to stay at its index.

Electra's `is_valid_switch_to_compounding_request` excludes validators with an assigned exit.

So a conversion cannot move the validator off its index either.
-/
theorem Run.scheduledCap_kept {g : ForkedBeaconState preset} {s : BeaconState preset fork}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, s⟩)
    (caps : CapOrder preset) (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {i : ValidatorIndex} {v : Validator} (found : s.validators.data[i.toNat]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, s⟩ y) :
    ∃ w, y.state.validators.data[i.toNat]? = some w ∧
      capBoundAt preset y.fork w = capBoundAt preset fork v := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  induction run with
  | nil => exact ⟨v, found, rfl⟩
  | @snoc x y path step ih =>
    obtain ⟨f, state⟩ := x
    have same : f = fork := Run.fork_eq_of_pq path pq
    subst f
    obtain ⟨m, read, -⟩ := ih
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have history := pre.append path
      have sets := history.attestingSetsWellFormed lookahead
        (.of_lt (by rw [genesis.phase0]; decide) _)
      obtain ⟨_, conv, _, _, _, _, _, _, _, _, _, ledger, -⟩ :=
        BlockCredits.block_balances sets
          (history.invariant genesis.invariant).balancesMatch blockRun.processedOk
      -- A conversion would change a noncompounding source into a compounding validator.
      have outside : i ∉ conv := by
        intro member
        obtain ⟨w, written, compound⟩ := ledger.switched i member
        obtain ⟨m', read', life⟩ := (path.registryLifecycle_of_pq (Nat.le_trans (by decide)
          pq)).validators _ _ found
        obtain rfl := Option.some.inj (read.symm.trans read')
        have frozen := (Internal.CapStep.block caps blockRun.processedOk).1.frozen
          _ _ _ read written (fun far => assigned ((life.exitEpoch assigned).symm.trans far))
        exact Bool.noConfusion ((ledger.fresh i member m read).symm.trans (frozen.2 compound))
      obtain ⟨w, written, -, -⟩ := ledger.kept i m outside read
      exact ⟨w, written, capBoundAt_eq_of_izar izar _ _⟩
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgrades⟩ := bind_ok_iff.mp ok
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨fork, advanced⟩) pq upgrades
      obtain ⟨slot, rfl⟩ := advanceSlot_steps advancedOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok slot.cachedOk
      have cached : slot.cached.validators.data[i.toNat]? = some m := by rw [cachedEq]; exact read
      obtain ⟨_, epoch⟩ | ⟨_, unchanged⟩ := epochIfLast_cases slot.epochedOk
      · have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
        simp only [processEpoch, altair, ↓reduceDIte] at epoch
        obtain ⟨w, written, -⟩ := processEpochAltair_credentials epoch cached
        exact ⟨w, written, capBoundAt_eq_of_izar izar _ _⟩
      · exact ⟨m, by change slot.epoched.validators.data[i.toNat]? = _; rwa [unchanged],
          capBoundAt_eq_of_izar izar _ _⟩

/-- The members of the split core with an exit in the next `d` epochs. -/
def nearExitCore (source : BeaconState preset fork) (core : AttestingSet preset) (d : ℕ) :
    Finset ValidatorIndex :=
  core.core.data.toList.toFinset.filter fun i => (source.validators.data[i.toNat]?).any fun v =>
    v.exitEpoch != FAR_FUTURE_EPOCH && decide (getCurrentEpoch source < v.exitEpoch) &&
      decide (v.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + d)

/-- Charge the split core once per departing index, even when each balance is read separately.

The credential cap covers growth from chained consolidations between the split and departure.
-/
theorem Run.splitCore_exitWeights_le {g : ForkedBeaconState preset}
    {source : BeaconState preset fork} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, source⟩) (caps : CapOrder preset)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {core : AttestingSet preset}
    (held : getAttestingSet source pq (getCurrentEpoch source) = .ok core)
    {d : ℕ} (depth : d ≤ 4) (seed : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (finite : (getCurrentEpoch source).toNat + d < FAR_FUTURE_EPOCH.toNat)
    (states : ValidatorIndex → BeaconState preset fork) (epochs : ValidatorIndex → Epoch)
    (departures : Finset ValidatorIndex) (members : departures ⊆ core.core.data.toList.toFinset)
    (reached : ∀ i ∈ departures, Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, states i⟩))
    (within : ∀ i ∈ departures, getCurrentEpoch source ≤ epochs i ∧
      (epochs i).toNat ≤ (getCurrentEpoch source).toNat + d)
    (exited : ∀ i ∈ departures, exitedBy (states i) (epochs i) i = true) :
    stake (fun i => balanceAt (states i) i.toNat) departures ≤
      stake (fun i => ((source.validators.data[i.toNat]?).map
        (fun v => (capBoundAt preset fork v).toNat)).getD 0) (nearExitCore source core d) := by
  have sets := pre.attestingSetsWellFormed lookahead
    (.of_lt (by rw [genesis.phase0]; decide) _)
  have inside : departures ⊆ nearExitCore source core d := by
    intro i hi
    have mem : i ∈ core.members := by
      simp only [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp (members hi))
    have small := sets.inRange pq _ _ held i mem
    have read := Array.getElem?_eq_getElem small
    obtain ⟨run⟩ := reached i hi
    obtain ⟨lo, upper⟩ := within i hi
    have fixed : epochs i ≤ activityFixedEpoch source := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      have top := (epochs i).toNat_lt
      omega
    have notFar : epochs i ≠ FAR_FUTURE_EPOCH := fun eq => by rw [eq] at upper; omega
    obtain ⟨assigned, after, before⟩ := Run.exit_of_exitedBy pq run read
      (sets.active pq _ _ held i mem _ read) lo fixed notFar (exited i hi)
    exact Finset.mem_filter.mpr ⟨members hi, by
      simpa only [read, Option.any_some, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] using
        And.intro (And.intro assigned (UInt64.lt_iff_toNat_lt.mpr after)) (before.trans upper)⟩
  -- Each run may read a different departure weight, but each index contributes only once.
  apply Nat.le_trans _ (Finset.sum_le_sum_of_subset inside)
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨run⟩ := reached i hi
  have near := (Finset.mem_filter.mp (inside hi)).2
  cases read : source.validators.data[i.toNat]? with
  | none => simp [read] at near
  | some v =>
    simp only [read, Option.any_some, Bool.and_eq_true, bne_iff_ne] at near
    obtain ⟨w, written, stable⟩ := Run.scheduledCap_kept genesis pre caps pq lookahead read
      near.1.1 run
    have top := (pre.append run).effectiveBalance_le_capBoundAt genesis caps izarCap w
      (Array.mem_of_getElem? written)
    rw [stable] at top
    simpa only [balanceAt, read, written, Option.map_some, Option.getD_some] using
      UInt64.le_iff_toNat_le.mp top

private theorem held_active {s : BeaconState preset fork} {pq : .pq ≤ fork}
    (sets : AttestingSetsWellFormed s) {i : ValidatorIndex} (member : i ∈ heldCoreSets s pq) :
    ∃ e, e.toNat ≤ (getCurrentEpoch s).toNat + 1 ∧ isActiveAt s e i.toNat = true := by
  have readActive (e : Epoch) (h : i ∈ coreSetAt s pq e) : isActiveAt s e i.toNat = true := by
    unfold coreSetAt at h
    split at h
    next set ok =>
      have mem : i ∈ set.members := by
        simp only [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
        exact Or.inl (List.mem_toFinset.mp h)
      have read := Array.getElem?_eq_getElem (sets.inRange pq _ _ ok i mem)
      simpa [isActiveAt, read] using sets.active pq _ _ ok i mem _ read
    next => simp at h
  rcases Finset.mem_union.mp member with older | next
  · rcases Finset.mem_union.mp older with prev | cur
    · exact ⟨_, by rw [getPreviousEpoch_toNat]; omega, readActive _ prev⟩
    · exact ⟨_, by omega, readActive _ cur⟩
  · exact ⟨_, Nat.mod_le _ _, readActive _ next⟩

/-- A validator whose exit the finalized state fixes weighs at most its charge at the split.

The charge is its cap at the call, or its effective balance at the finalized state if larger.

The validator is active before its exit, so the finalized state already holds that exit.

From PQ a validator with an exit keeps its cap, and its effective balance rises at most to it. -/
private theorem balanceAt_split_le_of_exit (pq : .pq ≤ fork)
    {fin split pulled : BeaconState preset fork}
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    {i : ValidatorIndex} {v : Validator} (read : split.validators.data[i.toNat]? = some v)
    (set : v.exitEpoch ≠ FAR_FUTURE_EPOCH) {e : Epoch} (before : e < v.exitEpoch)
    (active : isActiveAt split e i.toNat = true)
    (fixed : v.exitEpoch ≤ activityFixedEpoch fin) :
    balanceAt split i.toNat ≤
      max (PinTerms.capAt ⟨fork, pulled⟩ i.toNat) (balanceAt fin i.toNat) := by
  have kept := activeKept_of_chainSteps_of_pq toSplit.chainSteps (Nat.le_trans (by decide) pq)
  have actFin := (kept e (UInt64.le_trans (UInt64.le_of_lt before) fixed) i.toNat).symm.trans active
  have outFin := kept v.exitEpoch fixed i.toNat
  cases readF : fin.validators.data[i.toNat]? with
  | none => simp [isActiveAt, readF] at actFin
  | some u =>
    simp [isActiveAt, readF, isActiveValidator] at actFin
    have setF : u.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro eq
      have started := UInt64.le_trans actFin.1 (UInt64.le_of_lt before)
      have below : v.exitEpoch < FAR_FUTURE_EPOCH := UInt64.lt_of_le_of_ne
        (UInt64.le_iff_toNat_le.mpr (by
          change _ ≤ 2 ^ 64 - 1
          have := v.exitEpoch.toNat_lt
          omega)) set
      simp [isActiveAt, readF, read, isActiveValidator, eq, started, below] at outFin
    obtain ⟨capSplit, effective⟩ := toSplit.exited_cap_effective pq readF setF
    obtain ⟨capPulled, -⟩ := toPulled.exited_cap_effective pq read set
    change effectiveAt ⟨fork, split⟩ i.toNat ≤
      max (EthLib.Consensus.capAt ⟨fork, pulled⟩ i.toNat) (effectiveAt ⟨fork, fin⟩ i.toNat)
    rw [capPulled, capSplit]
    exact effective

/-- At depth four, the pulled registry's cohort pays all departures at the pin's prices.

An endpoint core supplies an epoch of activity before the exit.

Activity at that epoch and inactivity at the exit are already fixed at the split.

The assigned exit then persists on the pulled branch.
-/
theorem pinExitEnvelopeLaw_of_run {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (_caps : CapOrder preset) (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤
      preset.MAX_SEED_LOOKAHEAD.toNat) (seed : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    PinExitEnvelopeLaw (fork := fork) config checks g := by
  intro pq fin split pulled last ⟨toFin⟩ ⟨toSplit⟩ ⟨toPulled⟩ ⟨toLast⟩ depth lastLe D departed
  have pre := toFin.append toSplit
  have finLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toSplit.chainSteps)
  change (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat at finLe
  unfold pinDepth at depth
  have beforeP : g.fork < .pq := by rw [genesis.phase0]; decide
  have old := pre.attestingSetsWellFormed lookahead (.of_lt beforeP _)
  have endSets := (pre.append toLast).attestingSetsWellFormed lookahead (.of_lt beforeP _)
  have point (i : ValidatorIndex) (mem : i ∈ D) : i.toNat < pulled.validators.data.size ∧
      pinCohortMember pulled fin i.toNat = true ∧
      pinPrice split pulled fin i ≤
        max (PinTerms.capAt ⟨fork, pulled⟩ i.toNat) (balanceAt fin i.toNat) := by
    obtain ⟨held, w, readW, _, lo, hi⟩ := departed i mem
    have far : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      have h := Nat.div_le_div_left slots (by decide : 0 < 2) (a := last.slot.toNat)
      rw [getCurrentEpoch_toNat] at hi
      have := last.slot.toNat_lt
      intro eq
      rw [eq] at hi
      change 2^64-1 ≤ _ at hi
      omega
    have fixed : w.exitEpoch ≤ activityFixedEpoch split := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      have := w.exitEpoch.toNat_lt
      omega
    have kept := activeKept_of_chainSteps_of_pq toLast.chainSteps (Nat.le_trans (by decide) pq)
    have someActive : ∃ e, e < w.exitEpoch ∧ isActiveAt split e i.toNat = true := by
      rcases Finset.mem_union.mp held with h | h
      · obtain ⟨e, small, act⟩ := held_active old h
        change e.toNat ≤ (getCurrentEpoch split).toNat + 1 at small
        exact ⟨e, UInt64.lt_iff_toNat_lt.mpr (by omega), act⟩
      · obtain ⟨e, _, act⟩ := held_active endSets h
        have bounds := act
        simp [isActiveAt, readW, isActiveValidator] at bounds
        have same := kept e (UInt64.le_trans (UInt64.le_of_lt bounds.2) fixed) i.toNat
        exact ⟨e, bounds.2, same.symm.trans act⟩
    obtain ⟨e, before, act⟩ := someActive
    have inactive := kept w.exitEpoch fixed i.toNat
    cases read : split.validators.data[i.toNat]? with
    | none => simp [isActiveAt, read] at act
    | some v =>
      simp [isActiveAt, read, isActiveValidator] at act
      have started := UInt64.le_trans act.1 (UInt64.le_of_lt before)
      simp [isActiveAt, readW, read, isActiveValidator, started] at inactive
      have set : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
        intro eq
        rw [eq] at inactive
        apply far (UInt64.le_antisymm _ inactive)
        rw [UInt64.le_iff_toNat_le]
        change _ ≤ 2^64-1
        have := w.exitEpoch.toNat_lt
        omega
      obtain ⟨a, readA, life⟩ := (toLast.registryLifecycle_of_pq (Nat.le_trans (by decide)
        pq)).validators _ _ read
      obtain rfl := Option.some.inj (readW.symm.trans readA)
      obtain ⟨b, readB, other⟩ := (toPulled.registryLifecycle_of_pq (Nat.le_trans (by decide)
        pq)).validators _ _ read
      have exitEq := (other.exitEpoch set).trans (life.exitEpoch set).symm
      have cohort : pinCohortMember pulled fin i.toNat = true := by
        simp [pinCohortMember, readB, exitEq]; omega
      refine ⟨(Array.getElem?_eq_some_iff.mp readB).1, cohort, ?_⟩
      have exitW : w.exitEpoch = v.exitEpoch := life.exitEpoch set
      -- Up to depth 4 the finalized state already fixes the activity at the exit epoch.
      have fixedFin : v.exitEpoch ≤ activityFixedEpoch fin := by
        rw [← exitW, UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
        have := w.exitEpoch.toNat_lt
        omega
      have actSplit : isActiveAt split e i.toNat = true := by
        simp [isActiveAt, read, isActiveValidator, act]
      simp only [pinPrice, cohort, ↓reduceIte]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        balanceAt_split_le_of_exit pq toSplit toPulled read set (exitW ▸ before) actSplit fixedFin⟩
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  unfold stake pinCohort
  refine Finset.sum_le_sum_of_injOn UInt64.toNat (fun _ _ _ _ eq => UInt64.toNat_inj.mp eq)
    ?_ (fun i h => (point i h).2.2) (fun _ _ _ => Nat.zero_le _)
  intro n member
  obtain ⟨i, h, rfl⟩ := Finset.mem_image.mp member
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (point i h).1, (point i h).2.1⟩

/-- Up to `pinDeepLimit`, the pulled cohort pays each run-supported departure but the bookings.

The bookings after the split fit `pinPostEnvelope` at their booked prices.

A key with an exit at the split keeps it on both branches, so the pulled cohort holds it.

A key with none, whose exit lands by the branch's end, gets it on the run.

Its activity before the exit is fixed at the split only up to the seed lookahead.

So the exit lands after the split's epoch plus the lookahead: a booking after the split.

Those bookings fit the window's churns (`Run.pinPostBookings_le`).

They also fit, once, what the finalized state's queues carry above the PQ churns.

No assumption on the carries is needed: from PQ the queues drain (`Run.pinCarries_within`).

On the call's branch the pulled cohort holds every departure.

The limit is depth 4, so the finalized state holds each departure's exit (`pinDeepGuard`).

That fixes each departure's cap, and with it the price in `pinCohort`. -/
theorem pinRunExitLaw_of_run {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (caps : CapOrder preset) (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (seed : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    PinRunExitLaw (fork := fork) config checks g := by
  classical
  intro pq fin split pulled last ⟨toFin⟩ ⟨toSplit⟩ ⟨toPulled⟩ toLast depth lastLe D departed
  have pre := toFin.append toSplit
  have finLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toSplit.chainSteps)
  change (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat at finLe
  have beforeP : g.fork < .pq := by rw [genesis.phase0]; decide
  -- The deep limit is depth 4, so the finalized state fixes every departure's exit.
  have shallow : (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤ 4 := depth
  -- A departure whose exit the split fixes had that exit at the split.
  have early (i : ValidatorIndex) (mem : i ∈ D) {w : Validator}
      (readW : last.validators.data[i.toNat]? = some w)
      (fixed : w.exitEpoch ≤ activityFixedEpoch split) :
      ∃ v e, split.validators.data[i.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.exitEpoch = v.exitEpoch ∧ e < v.exitEpoch ∧ isActiveAt split e i.toNat = true := by
    obtain ⟨held, w', readW', _, lo, hi⟩ := departed i mem
    obtain rfl := Option.some.inj (readW.symm.trans readW')
    have far : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      have h := Nat.div_le_div_left slots (by decide : 0 < 2) (a := last.slot.toNat)
      rw [getCurrentEpoch_toNat] at hi
      have := last.slot.toNat_lt
      intro eq
      rw [eq] at hi
      change 2^64-1 ≤ _ at hi
      omega
    have kept := activeKept_of_chainSteps_of_pq toLast.chainSteps (Nat.le_trans (by decide) pq)
    have someActive : ∃ e, e < w.exitEpoch ∧ isActiveAt split e i.toNat = true := by
      obtain ⟨mid, ⟨toMid⟩, ⟨midToLast⟩, member⟩ := held
      have midSets := ((pre.append toMid)).attestingSetsWellFormed lookahead (.of_lt beforeP _)
      obtain ⟨e, small, actMid⟩ := held_active midSets member
      change e.toNat ≤ (getCurrentEpoch mid).toNat + 1 at small
      -- The state fixes its activity at that epoch, so it holds at the branch's end.
      have midFixed : e ≤ activityFixedEpoch mid := by
        rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
        have := e.toNat_lt
        omega
      have act : isActiveAt last e i.toNat = true :=
        (activeKept_of_chainSteps_of_pq midToLast.chainSteps (Nat.le_trans (by decide) pq) e
          midFixed i.toNat).trans actMid
      have bounds := act
      simp [isActiveAt, readW, isActiveValidator] at bounds
      have same := kept e (UInt64.le_trans (UInt64.le_of_lt bounds.2) fixed) i.toNat
      exact ⟨e, bounds.2, same.symm.trans act⟩
    obtain ⟨e, before, act⟩ := someActive
    have inactive := kept w.exitEpoch fixed i.toNat
    cases read : split.validators.data[i.toNat]? with
    | none => simp [isActiveAt, read] at act
    | some v =>
      simp [isActiveAt, read, isActiveValidator] at act
      have started := UInt64.le_trans act.1 (UInt64.le_of_lt before)
      simp [isActiveAt, readW, read, isActiveValidator, started] at inactive
      have set : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
        intro eq
        rw [eq] at inactive
        apply far (UInt64.le_antisymm _ inactive)
        rw [UInt64.le_iff_toNat_le]
        change _ ≤ 2^64-1
        have := w.exitEpoch.toNat_lt
        omega
      obtain ⟨a, readA, life⟩ := (toLast.registryLifecycle_of_pq (Nat.le_trans (by decide)
        pq)).validators _ _ read
      obtain rfl := Option.some.inj (readW.symm.trans readA)
      have exitW : w.exitEpoch = v.exitEpoch := life.exitEpoch set
      exact ⟨v, e, rfl, set, exitW, exitW ▸ before, by
        simp [isActiveAt, read, isActiveValidator, act]⟩
  -- A key with an exit at the split keeps it on the pulled branch, in the pulled cohort.
  have keptCohort (i : ValidatorIndex) (mem : i ∈ D) {v : Validator}
      (read : split.validators.data[i.toNat]? = some v) (set : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
      pinCohortMember pulled fin i.toNat = true := by
    obtain ⟨-, w, readW, _, lo, hi⟩ := departed i mem
    obtain ⟨a, readA, life⟩ := (toLast.registryLifecycle_of_pq (Nat.le_trans (by decide)
      pq)).validators _ _ read
    obtain rfl := Option.some.inj (readW.symm.trans readA)
    obtain ⟨b, readB, other⟩ := (toPulled.registryLifecycle_of_pq (Nat.le_trans (by decide)
      pq)).validators _ _ read
    have exitEq := (other.exitEpoch set).trans (life.exitEpoch set).symm
    simp [pinCohortMember, readB, exitEq]; omega
  -- The bookings after the split: keys of the split outside the pulled cohort.
  let post := D.filter fun i => pinCohortMember pulled fin i.toNat = false ∧
    (split.validators.data[i.toNat]?).isSome
  have fresh : ∀ i ∈ post, ∃ old w, split.validators.data[i.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ last.validators.data[i.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch last).toNat := by
    intro i member
    obtain ⟨mem, outside, present⟩ := Finset.mem_filter.mp member
    obtain ⟨old, read⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨-, w, readW, _, lo, hi⟩ := departed i mem
    have unset : old.exitEpoch = FAR_FUTURE_EPOCH := by
      by_contra set
      rw [keptCohort i mem read set] at outside
      exact absurd outside (by simp)
    have late : (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        w.exitEpoch.toNat := by
      by_contra notLate
      have fixed : w.exitEpoch ≤ activityFixedEpoch split := by
        rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
        have := w.exitEpoch.toNat_lt
        omega
      obtain ⟨v, _, read', set, _⟩ := early i mem readW fixed
      obtain rfl := Option.some.inj (read.symm.trans read')
      exact set unset
    refine ⟨old, w, read, unset, readW, fun far => ?_, late, hi⟩
    rw [far] at late
    have := (getCurrentEpoch split).toNat_lt
    change _ < 2 ^ 64 - 1 at late
    have h := Nat.div_le_div_left slots (by decide : 0 < 2) (a := last.slot.toNat)
    rw [getCurrentEpoch_toNat] at hi
    have := last.slot.toNat_lt
    rw [far] at hi
    change 2^64-1 ≤ _ at hi
    omega
  obtain ⟨booked, bookedOk, bookedLe⟩ :=
    Run.pinPostBookings_le genesis caps order izarCap fits pq toFin toSplit toLast post fresh
  refine ⟨post, Finset.filter_subset _ _, booked, bookedOk,
    fun i member => (Finset.mem_filter.mp member).2.1, ?_, ?_, ?_⟩
  · -- On the call's branch every departure exits by the pulled state, in its cohort.
    rintro rfl
    refine Finset.filter_eq_empty_iff.mpr fun i mem both => ?_
    have outside := both.1
    obtain ⟨-, w, readW, _, lo, hi⟩ := departed i mem
    have cohort : pinCohortMember last fin i.toNat = true := by
      simp [pinCohortMember, readW]; omega
    rw [cohort] at outside
    exact absurd outside (by simp)
  · -- The bookings land after the lookahead past the split, by the counted state.
    unfold pinPostEnvelope
    by_cases small : pinDepth pulled fin ≤ preset.MAX_SEED_LOOKAHEAD.toNat + 1
    · -- Up to the lookahead none lands.
      rw [ite_eq_left_iff.mpr fun no => absurd small no]
      have pulledLe := Nat.sub_le_iff_le_add.mp small
      have none : post = ∅ := Finset.eq_empty_of_forall_notMem fun i member => by
        obtain ⟨_, w, _, _, _, _, late, due⟩ := fresh i member
        have := lastLe
        omega
      simp [none, stake]
    · rw [ite_eq_right_iff.mpr fun yes => absurd yes small, pinExitEnvelope_eq_churns]
      refine bookedLe.trans ?_
      have window : (getCurrentEpoch last).toNat -
          ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) ≤
          pinDepth pulled fin - (preset.MAX_SEED_LOOKAHEAD.toNat + 1) := by
        unfold pinDepth
        omega
      have := Nat.mul_le_mul_right
        (pinExitChurn config preset + pinConsolidationChurn config preset) window
      omega
  · -- The rest have their exit at the finalized state, so the pulled cohort pays them.
    have priced : ∀ i ∈ D \ post, pinPrice split pulled fin i ≤
        if pinCohortMember pulled fin i.toNat = true then
          max (PinTerms.capAt ⟨fork, pulled⟩ i.toNat) (balanceAt fin i.toNat) else 0 := by
      intro i member
      have mem := (Finset.mem_sdiff.mp member).1
      obtain ⟨-, w, readW, _, lo, hi⟩ := departed i mem
      have fixed : w.exitEpoch ≤ activityFixedEpoch split := by
        rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
        have := w.exitEpoch.toNat_lt
        omega
      obtain ⟨v, e, read, set, exitW, before, active⟩ := early i mem readW fixed
      have fixedFin : v.exitEpoch ≤ activityFixedEpoch fin := by
        rw [← exitW, UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
        have := w.exitEpoch.toNat_lt
        omega
      simp only [pinPrice, keptCohort i mem read set, ↓reduceIte]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        balanceAt_split_le_of_exit pq toSplit toPulled read set before active fixedFin⟩
    refine (Finset.sum_le_sum priced).trans ?_
    rw [← Finset.sum_filter]
    unfold pinCohort
    refine Finset.sum_le_sum_of_injOn UInt64.toNat (fun _ _ _ _ eq => UInt64.toNat_inj.mp eq)
      ?_ (fun _ _ => Nat.le_refl _) (fun _ _ _ => Nat.zero_le _)
    intro n member
    obtain ⟨i, h, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨-, cohort⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, cohort⟩
    unfold pinCohortMember at cohort
    cases read : pulled.validators.data[i.toNat]? with
    | none => simp [read] at cohort
    | some b => exact (Array.getElem?_eq_some_iff.mp read).1

end EthLib.Consensus.Models.Network
