module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreReserves
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPostBookings
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBridgeBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCoreLedger
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.StoredBound
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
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
      obtain ⟨_, _, conv, _, _, _, _, _, _, _, _, _, ledger, -⟩ :=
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
      obtain ⟨_, epoch⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases slot.epochedOk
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

/-- A member of a core that a well-formed state holds is active at the core's epoch. -/
private theorem core_active {s : BeaconState preset fork} {pq : .pq ≤ fork}
    (sets : AttestingSetsWellFormed s) {i : ValidatorIndex} (e : Epoch)
    (h : i ∈ coreSetAt s pq e) : isActiveAt s e i.toNat = true := by
  unfold coreSetAt at h
  split at h
  next set ok =>
    have mem : i ∈ set.members := by
      simp only [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp h)
    have read := Array.getElem?_eq_getElem (sets.inRange pq _ _ ok i mem)
    simpa [isActiveAt, read] using sets.active pq _ _ ok i mem _ read
  next => simp at h

private theorem held_active {s : BeaconState preset fork} {pq : .pq ≤ fork}
    (sets : AttestingSetsWellFormed s) {i : ValidatorIndex} (member : i ∈ heldCoreSets s pq) :
    ∃ e, e.toNat ≤ (getCurrentEpoch s).toNat + 1 ∧ isActiveAt s e i.toNat = true := by
  have readActive (e : Epoch) (h : i ∈ coreSetAt s pq e) : isActiveAt s e i.toNat = true :=
    core_active sets e h
  rcases Finset.mem_union.mp member with older | next
  · rcases Finset.mem_union.mp older with prev | cur
    · exact ⟨_, by rw [getPreviousEpoch_toNat]; omega, readActive _ prev⟩
    · exact ⟨_, by omega, readActive _ cur⟩
  · exact ⟨_, Nat.mod_le _ _, readActive _ next⟩

/-- From PQ a validator of the split weighs at most its cap at the call.

On a run from genesis its effective balance is at most its stored maximum.

The run to the call keeps that maximum. -/
private theorem balanceAt_split_le_capAt {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (pq : .pq ≤ fork)
    {split pulled : BeaconState preset fork} (pre : Run config checks g ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    {i : ValidatorIndex} {v : Validator} (read : split.validators.data[i.toNat]? = some v) :
    balanceAt split i.toNat ≤ PinTerms.capAt ⟨fork, pulled⟩ i.toNat := by
  have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨w, readW, same⟩ := toPulled.maxEffectiveBalance_eq izar read
  have readP : pulled.validators.data[i.toNat]? = some w := readW
  have own := UInt64.le_iff_toNat_le.mp (pre.effectiveBalance_le_maxEffectiveBalance genesis caps
    izar v (Array.mem_of_getElem? read))
  simpa [balanceAt, PinTerms.capAt, read, readP, maxEffectiveBalanceAtFork, izar, same]
    using own

/-- **Within depth four, a core member that exits on a branch is outside the call's next core.**

If the call's current core still holds it, the call's turnover pays for it.

If not, it costs nothing here.

The branch ends at most three epochs after the split, where activity is already fixed.

So a member that is inactive at the branch's end is inactive at the call's next core too.

A validator that the branch admitted had no booked exit then, so it stays active until the end.
-/
theorem pinExitTurnoverLaw_of_run {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (window : RingWindow preset) (seed : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    PinExitTurnoverLaw (fork := fork) config checks g := by
  intro pq fin split pulled last ⟨toFin⟩ ⟨toSplit⟩ ⟨toPulled⟩ ⟨toLast⟩ depth lastLe v exited
  obtain ⟨-, w, found, -, ended⟩ := exited
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have finLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toSplit.chainSteps)
  change (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat at finLe
  unfold pinDepth at depth
  have below := getCurrentEpoch_succ_lt_farFuture slots pulled
  have farBound := FAR_FUTURE_EPOCH.toNat_lt
  refine ⟨fun inNext => ?_, fun updates branch admitted => ?_⟩
  · -- A member of the call's next core is active there, and so on the other branch.
    have sets := ((toFin.append toSplit).append toPulled).attestingSetsWellFormed window.seedRoom
      (.of_lt (by rw [genesis.phase0]; decide) _)
    have active := core_active sets _ inNext
    have nextNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have fixed : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch split := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, nextNat]
      omega
    have keptP := activeKept_of_chainSteps_of_pq toPulled.chainSteps izar _ fixed v.toNat
    have keptL := activeKept_of_chainSteps_of_pq toLast.chainSteps izar _ fixed v.toNat
    have activeL : isActiveAt last (getCurrentEpoch pulled + 1) v.toNat = true :=
      keptL.trans (keptP.symm.trans active)
    obtain ⟨w', found', live⟩ := isActiveAt_eq_true_iff.mp activeL
    obtain rfl := Option.some.inj (found.symm.trans found')
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
    have after := UInt64.lt_iff_toNat_lt.mp live.2
    rw [nextNat] at after
    omega
  · -- The update that admitted it runs from a state `m` of the branch.
    obtain ⟨mid, toMid, churn, ledger, ⟨toEnd⟩, midEpoch⟩ := branch
    obtain ⟨u, inUpdates, inWritten⟩ := coreAdmittedSet_mem admitted
    obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp inUpdates
    obtain ⟨m, input, sameEpoch, -⟩ := ledger.onRun i bound
    obtain ⟨-, -, activeU, -, ⟨mToMid⟩⟩ := input.facts pq
    have epochU := ledger.epochAt i bound
    have length := ledger.length
    have epochM : (getCurrentEpoch m).toNat = (getCurrentEpoch split).toNat + i := by
      rw [sameEpoch]
      exact epochU
    have spread : (getCurrentEpoch split).toNat + i + 2 ≤ (getCurrentEpoch last).toNat := by
      omega
    have writtenNat : (getCurrentEpoch updates[i] + 2).toNat =
        (getCurrentEpoch split).toNat + i + 2 := by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    cases ok : processAttestingSetUpdate config updates[i] pq with
    | error _ => simp [updateWritten, ok] at inWritten
    | ok after =>
      obtain ⟨-, entrants⟩ := PinBridge.written_live window.lookahead ok
      obtain ⟨a, readU, activeA, -, far⟩ := entrants v inWritten
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeA
      -- From the epoch that the update writes to the branch's end, the entrant is active.
      have live : ∀ t : Epoch, (getCurrentEpoch split).toNat + i + 2 ≤ t.toNat →
          t.toNat ≤ (getCurrentEpoch last).toNat → t < w.exitEpoch := by
        intro t low high
        have fixed : t ≤ activityFixedEpoch m := by
          rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
          omega
        have atU : isActiveAt updates[i] t v.toNat = true := by
          refine isActiveAt_eq_true_iff.mpr ⟨a, readU, ?_⟩
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨UInt64.le_trans activeA.1 (UInt64.le_iff_toNat_le.mpr (by omega)), ?_⟩
          rw [far]
          exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        have atM := (activeU t fixed v.toNat).symm.trans atU
        have atL : isActiveAt last t v.toNat = true :=
          (activeKept_of_chainSteps_of_pq (mToMid.append toEnd).chainSteps izar t fixed
            v.toNat).trans atM
        obtain ⟨w', found', alive⟩ := isActiveAt_eq_true_iff.mp atL
        obtain rfl := Option.some.inj (found.symm.trans found')
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at alive
        exact alive.2
      -- So its exit is after that epoch, and then the entrant would be active at its exit.
      have first := UInt64.lt_iff_toNat_lt.mp
        (live (getCurrentEpoch updates[i] + 2) (by omega) (by omega))
      have self := UInt64.lt_iff_toNat_lt.mp (live w.exitEpoch (by omega) ended)
      omega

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

From PQ a cap is fixed and holds the effective balance, so it covers the price at the split. -/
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
      ∃ v, split.validators.data[i.toNat]? = some v ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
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
      exact ⟨v, rfl, set⟩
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
      obtain ⟨v, read', set⟩ := early i mem readW fixed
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
      obtain ⟨v, read, set⟩ := early i mem readW fixed
      simp only [pinPrice, keptCohort i mem read set, ↓reduceIte]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        (balanceAt_split_le_capAt genesis caps pq pre toPulled read).trans (Nat.le_max_left _ _)⟩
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
