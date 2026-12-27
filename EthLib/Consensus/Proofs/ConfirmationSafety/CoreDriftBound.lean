module

public import EthLib.Consensus.Proofs.ConfirmationSafety.CoreFallBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointMembership
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DriftBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointRun
import EthLib.Consensus.Proofs.Transition.EpochPositive
import Batteries.Data.UInt

/-!
# The stakes of a confirmed call drift at most `driftBound`

`losses_core` bounds what members of the source's core lose.

`gains_core` and `rises_le` bound what the members of a later core gain.

One ledger of the core updates gives both, so one entry budget pays for both.

`runDriftReserve_driftBound` adds them up.

`runCoreOmittedWithin_coreOmitted` uses only the losses, for the members that a later set lacks.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g : ForkedBeaconState preset} {source : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, source⟩} {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]

/-- Validators that updates each count at a price weigh at most what the updates count. -/
private theorem sum_le_counted (counted : BeaconState preset .pq → Finset ValidatorIndex)
    (updates : List (BeaconState preset .pq)) (price : ValidatorIndex → ℕ) :
    ∀ D : Finset ValidatorIndex,
      (∀ v ∈ D, ∃ u ∈ updates, v ∈ counted u ∧ price v ≤ effectiveBalanceNat u v) →
      ∑ v ∈ D, price v ≤
        (updates.map fun u => Models.stake (effectiveBalanceNat u) (counted u)).sum := by
  induction updates with
  | nil =>
    intro D priced
    refine le_of_eq (Finset.sum_eq_zero fun v member => ?_)
    obtain ⟨_, listed, -⟩ := priced v member
    simp at listed
  | cons u rest ih =>
    intro D priced
    classical
    rw [← Finset.sum_filter_add_sum_filter_not D
      fun v => v ∈ counted u ∧ price v ≤ effectiveBalanceNat u v, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ (ih _ fun v member => ?_)
    · refine (Finset.sum_le_sum fun v member => (Finset.mem_filter.mp member).2.2).trans ?_
      exact Finset.sum_le_sum_of_subset fun v member => (Finset.mem_filter.mp member).2.1
    · obtain ⟨inD, later⟩ := Finset.mem_filter.mp member
      obtain ⟨w, listed, here⟩ := priced v inD
      rcases List.mem_cons.mp listed with rfl | listed
      · exact absurd here later
      · exact ⟨w, listed, here⟩

/-- A smaller window from the same state is a window too. -/
theorem Setup.sooner {fin state early : BeaconState preset .pq}
    {history : Run config checks g ⟨.pq, fin⟩} (setup : Setup history state)
    (low : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch early).toNat)
    (high : (getCurrentEpoch early).toNat ≤ (getCurrentEpoch state).toNat) :
    Setup history early :=
  { setup with
    call := low
    shallow := high.trans setup.shallow
    seedReach := (Nat.add_le_add_right high 1).trans setup.seedReach
    delayReach := (Nat.add_le_add_right high 1).trans setup.delayReach
    vectorReach := by have := setup.vectorReach; omega
    within := fun z reach le => setup.within z reach (le.trans high) }

/-- The source holds its sets of the current and the next epoch. -/
theorem sets_held (setup : Setup history (epochsLater source 0)) :
    (∃ now, getAttestingSet source (Nat.le_refl _) (getCurrentEpoch source) = .ok now) ∧
      ∃ next, getAttestingSet source (Nat.le_refl _) (getCurrentEpoch source + 1) = .ok next := by
  have start := RingHolds.of_lt (by rw [setup.genesis.phase0]; decide) g.state
    (getCurrentEpoch g.state).toNat
  have hold := history.ringHolds setup.window.lookahead setup.window.three start
  have top := getCurrentEpoch_succ_lt_farFuture setup.twoSlots source
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  refine ⟨hold.held_current _, hold.held ?_ _⟩
  dsimp only [inWindow]
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Of two states on one run, a part of the run leads from one to the other. -/
theorem nested {x y m n : ForkedBeaconState preset} (a : Run config checks x m)
    (b : Run config checks m y) (c : Run config checks x n) (d : Run config checks n y)
    (same : a.append b = c.append d) :
    Nonempty (Run config checks m n) ∨ Nonempty (Run config checks n m) := by
  induction b with
  | nil => exact .inr ⟨d⟩
  | snoc b step ih =>
    cases d with
    | nil => exact .inl ⟨b.snoc step⟩
    | snoc d other =>
      obtain ⟨rfl, parts, -⟩ := Run.snoc.inj same
      exact ih d (eq_of_heq parts)

/-- Two states of one epoch on one run hold the same cores. -/
theorem previous_core (window : RingWindow preset) {mid y m : BeaconState preset .pq}
    -- One run passes both `mid` and `m`, in one epoch.
    (toMid : Run config checks ⟨.pq, source⟩ ⟨.pq, mid⟩)
    (toLast : Run config checks ⟨.pq, mid⟩ ⟨.pq, y⟩)
    (pre : Run config checks ⟨.pq, source⟩ ⟨.pq, m⟩) (rest : Run config checks ⟨.pq, m⟩ ⟨.pq, y⟩)
    -- Both parts join to the same run.
    (same : toMid.append toLast = pre.append rest)
    -- The two states are in one epoch.
    (epoch : (getCurrentEpoch m).toNat = (getCurrentEpoch mid).toNat) (t : Epoch) :
    -- They hold one core at each epoch.
    coreSetAt m (Nat.le_refl _) t = coreSetAt mid (Nat.le_refl _) t := by
  rcases nested _ _ _ _ same with run | run <;> obtain ⟨run⟩ := run
  · exact coreSetAt_kept window (Nat.le_refl _) run (hi := (getCurrentEpoch mid).toNat)
      (fun E low high => by omega) (by omega)
  · exact (coreSetAt_kept window (Nat.le_refl _) run (hi := (getCurrentEpoch mid).toNat)
      (fun E low high => by omega) (by omega)).symm

/-- No orbit of the window's last end holds a member of the core two epochs after the source's. -/
theorem apart_of_previous {k : ℕ}
    -- The window from the source runs to its `k`-th later epoch.
    (setup : Setup history (epochsLater source k))
    -- A run goes from the source through `mid` to `y`.
    {mid y : BeaconState preset .pq} (toMid : Run config checks ⟨.pq, source⟩ ⟨.pq, mid⟩)
    (toLast : Run config checks ⟨.pq, mid⟩ ⟨.pq, y⟩)
    -- `mid` is `k` epochs after the source, and `y` one epoch after `mid`.
    (midEpoch : (getCurrentEpoch mid).toNat = (getCurrentEpoch source).toNat + k)
    -- `y` is one epoch after `mid`.
    (ends : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1)
    {v : ValidatorIndex}
    -- With four ends, `v` is in the core that `mid` holds for the epoch before its own.
    (inCore : k ≤ 2 ∨ k = 3 ∧ v ∈ coreSetAt mid (Nat.le_refl _) (getPreviousEpoch mid)) :
    -- No set whose votes the later ends pay has `v` in its orbit.
    Apart (toMid.append toLast) v.toNat := by
  rcases inCore with few | ⟨rfl, core⟩
  · exact Apart.of_short (by dsimp only; omega)
  intro m pre rest joined lt far late set read inOrbit
  have ltNat := UInt64.lt_iff_toNat_lt.mp lt
  obtain ⟨mf, m⟩ := m
  obtain rfl : mf = .pq := fork_eq_pq_of_le late
  dsimp only at far ltNat read
  have same : getPreviousEpoch m = getPreviousEpoch mid := UInt64.toNat_inj.mp (by
    rw [getPreviousEpoch_toNat, getPreviousEpoch_toNat]
    omega)
  rw [← same, ← previous_core setup.window toMid toLast pre rest joined (by omega)] at core
  unfold coreSetAt at core
  rw [read] at core
  have nodup := ((history.append pre).attestingSetsNodup_of_lt
    (by rw [setup.genesis.phase0]; decide)) (Nat.le_refl _) _ _ read
  rw [UInt64.ofNat_toNat] at inOrbit
  have whole := (Base.mergeSort_perm _ _).nodup_iff.mp nodup
  exact List.disjoint_of_nodup_append whole (List.mem_toFinset.mp core)
    (Array.mem_toList_iff.mpr inOrbit)

/-- **How a member of the source's core can count less at a later state.** -/
theorem member_cases {k : ℕ}
    -- The window from the source runs to its `k`-th later epoch.
    (setup : Setup history (epochsLater source k))
    -- The preset's maximum effective balances are whole increments.
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq)
    -- `epochsLater` is `k` epochs after the source.
    (epoch : (getCurrentEpoch (epochsLater source k)).toNat = (getCurrentEpoch source).toNat + k)
    -- A run goes from the source through `mid` to `y`, and `updates` are its core updates to `mid`.
    {mid y : BeaconState preset .pq} {churn : ℕ} {updates : List (BeaconState preset .pq)}
    (toMid : Run config checks ⟨.pq, source⟩ ⟨.pq, mid⟩)
    (ledger : Run.CoreLedger (Nat.le_refl _) toMid mid churn updates)
    (toLast : Run config checks ⟨.pq, mid⟩ ⟨.pq, y⟩)
    -- `mid` is `k` epochs after the source, and `y` one epoch after `mid`.
    (midEpoch : (getCurrentEpoch mid).toNat = (getCurrentEpoch source).toNat + k)
    -- `y` is one epoch after `mid`.
    (ends : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1)
    {v : ValidatorIndex}
    -- An honest validator is unslashed at `y`.
    (clean : v ∈ J → (slashedFlagAt y v.toNat).getD false = false)
    -- It is in the source's core.
    (member : v ∈ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source)) :
    -- The source's next core already lacks it.
    v ∉ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source + 1) ∨
      -- Or the source shows its exit.
      (v ∈ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source + 1) ∧
        isActiveAt source (getCurrentEpoch source + UInt64.ofNat (k + 1)) v.toNat = false) ∨
      -- Or an update pops it, after it lost at most `coreMostLoss`.
      (∃ u ∈ updates, v ∈ updatePopped config (Nat.le_refl _) u ∧
        balanceAt source v.toNat - balanceAt u v.toNat ≤
          coreMostLoss config J (Nat.le_refl _) source k v) ∨
      -- Or it is still in the core at `y`, and lost at most `coreMostLoss`.
      (v ∈ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) ∧
        balanceAt source v.toNat - balanceAt y v.toNat ≤
          coreMostLoss config J (Nat.le_refl _) source k v) := by
  classical
  have shallow := setup.shallow
  have seed := setup.seedReach
  have length := ledger.length
  have bound := (getCurrentEpoch y).toNat_lt
  have active : isActiveAt source (getCurrentEpoch source) v.toNat = true :=
    PinBranchDrift.active_of_coreSetAt (Nat.le_refl _) (setup.wellFormed .nil) member
  have most : ∀ j ≤ k, coreMemberLoss config J (Nat.le_refl _) source j v ≤
      coreMostLoss config J (Nat.le_refl _) source k v := fun j le =>
    Finset.le_sup (f := fun j => coreMemberLoss config J (Nat.le_refl _) source j v)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  by_cases next : v ∈ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source + 1)
  swap
  · exact .inl next
  refine .inr ?_
  have branch : PinBranchUpdates config checks (Nat.le_refl _) source y updates :=
    ⟨mid, toMid, churn, ledger, ⟨toLast⟩, by omega⟩
  -- The first update that drops the member pops it, or its exit is booked at the source.
  by_cases dropped : ∃ i, ∃ h : i < updates.length, v ∈ updateRead (Nat.le_refl _) updates[i] ∧
      v ∉ updateWritten config (Nat.le_refl _) updates[i]
  · obtain ⟨i, h, read, gone⟩ := dropped
    by_cases live : ∃ w, updates[i].validators.data[v.toNat]? = some w ∧
        isActiveValidator w (getCurrentEpoch updates[i] + 2) = true
    · refine .inr (.inl ⟨updates[i], List.getElem_mem h, ?_, ?_⟩)
      · unfold updatePopped
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨read, gone⟩, live⟩
      · obtain ⟨m, input, midEq, -⟩ := ledger.onRun i h
        obtain ⟨after, computed, pre, post, joined, kept⟩ := input.validators_eq
        have afterEpoch := input.after_epoch computed
        have epochI := ledger.epochAt i h
        have midNat := congrArg UInt64.toNat midEq
        have reached : (getCurrentEpoch m).toNat = (getCurrentEpoch source).toNat + i := by omega
        have later : (getCurrentEpoch (epochsLater source i)).toNat =
            (getCurrentEpoch source).toNat + i := by
          rw [epochsLater_epoch (by have := setup.twoSlots; omega) reached, reached]
        have lost := coreMember_fall (J := J) (setup.sooner (early := epochsLater source i)
          (by omega) (by omega)) aligned params (pre.snoc (.slot computed)) later (by omega) active
          (fun honest => by
            by_contra marked
            have := flag_kept (post.append toLast) (Bool.not_eq_false _ ▸ marked)
            simp [clean honest] at this)
          (Apart.of_short (by dsimp only; omega))
        have same : balanceAt updates[i] v.toNat = balanceAt after v.toNat := by
          unfold balanceAt
          rw [kept]
        rw [same]
        exact lost.trans (most i (by omega))
    · refine .inl ⟨next, ?_⟩
      have small : (getCurrentEpoch source + UInt64.ofNat (k + 1)).toNat =
          (getCurrentEpoch source).toNat + k + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := k + 1) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      have out : isActiveAt updates[i] (getCurrentEpoch updates[i] + 2) v.toNat = false := by
        by_contra on
        obtain ⟨w, found, on⟩ := isActiveAt_eq_true_iff.mp (Bool.not_eq_false _ ▸ on)
        exact live ⟨w, found, on⟩
      have gone := branch.inactive_of_exited setup.window setup.genesis history i h read out
        (getCurrentEpoch source + UInt64.ofNat (k + 1)) (by omega)
      rw [← activeKept_of_chainSteps_of_pq (toMid.append toLast).chainSteps
        (show Fork.izar ≤ Fork.pq by decide) _ (by
          rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
          dsimp only
          omega) v.toNat]
      exact gone
  -- Otherwise the member stays in every core of the window.
  · refine .inr (.inr ?_)
    have stays : ∀ i (h : i < updates.length),
        v ∈ updateWritten config (Nat.le_refl _) updates[i] := by
      intro i
      induction i with
      | zero =>
        intro h
        by_contra gone
        exact dropped ⟨0, h, by rw [branch.read_zero h]; exact next, gone⟩
      | succ i ih =>
        intro h
        by_contra gone
        exact dropped ⟨i + 1, h, by rw [branch.read_succ i h]; exact ih (by omega), gone⟩
    have run := toMid.append toLast
    have last : v ∈ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) := by
      rcases Nat.eq_zero_or_pos k with rfl | positive
      · rw [eq_epoch_succ setup.twoSlots source (t := getCurrentEpoch y) (by omega),
          coreSetAt_kept setup.window (Nat.le_refl _) run (hi := (getCurrentEpoch y).toNat)
            (fun E low high => by
              rw [← eq_epoch_succ setup.twoSlots source (t := getCurrentEpoch y) (by omega)]
              omega) (Nat.le_refl _)]
        exact next
      · rw [branch.coreSetAt_eq_written_of_fresh setup.window setup.twoSlots history (k - 1)
          (by omega) (getCurrentEpoch y) (by omega) (by omega)]
        exact stays _ _
    refine ⟨last, ?_⟩
    have apart : Apart (toMid.append toLast) v.toNat := by
      refine apart_of_previous setup toMid toLast midEpoch ends ?_
      have := setup.call
      by_cases few : k ≤ 2
      · exact .inl few
      -- `mid` holds the core that the first update wrote.
      have one : 1 < updates.length := by omega
      refine .inr ⟨by omega, ?_⟩
      obtain ⟨n, input, midEq, -⟩ := ledger.onRun 1 one
      obtain ⟨epochU, same, -, -, ⟨toEnd⟩⟩ := input.facts (Nat.le_refl _)
      have epochOne := ledger.epochAt 1 one
      have nNat := congrArg UInt64.toNat midEq
      have previous := getPreviousEpoch_toNat mid
      have here : getCurrentEpoch updates[1] + 1 = getPreviousEpoch mid := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        omega)
      rw [coreSetAt_kept setup.window (Nat.le_refl _) toEnd (hi := (getCurrentEpoch mid).toNat)
        (fun E low high => by omega) (Nat.le_refl _), ← here]
      have reads : updateRead (Nat.le_refl _) updates[1] =
          coreSetAt n (Nat.le_refl _) (getCurrentEpoch updates[1] + 1) := heldCore_congr (same _)
      rw [← reads, branch.read_succ 0 one]
      exact stays 0 (by omega)
    exact (coreMember_fall (J := J) setup aligned params (toMid.append toLast) epoch ends active
      clean apart).trans (most k (Nat.le_refl _))

/-- The state's core of its epoch is the last core that the updates before it wrote. -/
theorem last_core (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- `updates` are the core updates of a run up to `mid`, and `y` is one epoch after `mid`.
    {mid y : BeaconState preset .pq} {churn : ℕ} {updates : List (BeaconState preset .pq)}
    {toMid : Run config checks ⟨.pq, source⟩ ⟨.pq, mid⟩}
    (ledger : Run.CoreLedger (Nat.le_refl _) toMid mid churn updates)
    (toLast : Run config checks ⟨.pq, mid⟩ ⟨.pq, y⟩)
    -- `y` is one epoch after `mid`.
    (ends : (getCurrentEpoch y).toNat = (getCurrentEpoch mid).toNat + 1) :
    -- The core at `y` is the last one that the updates wrote.
    coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) =
      chainRead config (Nat.le_refl _) source updates updates.length := by
  rw [coreSetAt_kept window (Nat.le_refl _) toLast (hi := (getCurrentEpoch y).toNat)
    (fun E low high => by omega) (Nat.le_refl _), eq_epoch_succ twoSlots mid ends,
    coreSetAt_eq_heldCore, ledger.lastNext]

/-- **The members of a later core rise by at most `driftMoves`.** -/
theorem rises_le {k : ℕ}
    -- The window from the source runs to its `k`-th later epoch.
    (setup : Setup history (epochsLater source k))
    -- The estimates of the charge apply, and `driftChurn` bounds each churn that the window reads.
    (estimated : Estimated config (epochsLater source k) source)
    (limited : LimitsWithin config checks (epochsLater source k) source
      (driftChurn config (Nat.le_refl _) source k))
    -- `epochsLater` is `k` epochs after the source.
    (epoch : (getCurrentEpoch (epochsLater source k)).toNat = (getCurrentEpoch source).toNat + k)
    -- A run goes from the source through `mid` to `y`.
    {mid y : BeaconState preset .pq}
    (toMid : Run config checks ⟨.pq, source⟩ ⟨.pq, mid⟩)
    (toLast : Run config checks ⟨.pq, mid⟩ ⟨.pq, y⟩)
    -- `mid` is `k` epochs after the source, and `y` one epoch after `mid`.
    (midEpoch : (getCurrentEpoch mid).toNat = (getCurrentEpoch source).toNat + k)
    -- `y` is one epoch after `mid`.
    (ends : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1) :
    -- The rises of the core at `y` are within `driftMoves`.
    ∑ v ∈ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y),
      (toMid.append toLast).keyEndRise v.toNat ≤ driftMoves config (Nat.le_refl _) source k := by
  classical
  have shallow := setup.shallow
  set T := coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) with TEq
  set held := heldCoreSets source (Nat.le_refl _) with heldEq
  set own := (T ∩ held).filter fun v =>
    k ≤ 2 ∨ k = 3 ∧ v ∈ coreSetAt mid (Nat.le_refl _) (getPreviousEpoch mid) with ownEq
  have depth : pinDepth (epochsLater source k) source - 1 = k + 1 := by
    unfold pinDepth
    omega
  have ownHeld : own ⊆ held := fun v member =>
    (Finset.mem_inter.mp (Finset.mem_filter.mp member).1).2
  have run := toMid.append toLast
  have nil : ∀ {z : ForkedBeaconState preset} (r : Run config checks ⟨.pq, source⟩ z),
      Run.nil.append r = r := fun r => by
    induction r with
    | nil => rfl
    | snoc r step ih => exact congrArg (fun r => r.snoc step) ih
  obtain ⟨up, down, sh, moves, shSum, upSum, -⟩ := branch_moves setup estimated limited
    (Finset.empty_subset own) ownHeld .nil (toMid.append toLast) (call := y) (Nat.le_refl _)
    (by omega) T
    (.inr fun m head rest joined before => ⟨fun v inT => by
      rw [TEq, coreSetAt_kept setup.window (Nat.le_refl _) rest (hi := (getCurrentEpoch y).toNat)
        (fun E low high => by omega) (Nat.le_refl _),
        eq_epoch_succ setup.twoSlots m before.symm] at inT
      exact Finset.mem_union_right _ inT, fun v inT old => by
      by_cases mine : v ∈ own
      · exact .inl mine
      have far : ¬(k ≤ 2 ∨ k = 3 ∧
          v ∈ coreSetAt mid (Nat.le_refl _) (getPreviousEpoch mid)) := fun yes =>
        mine (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨inT, old⟩, yes⟩)
      have same : getPreviousEpoch m = getPreviousEpoch mid := UInt64.toNat_inj.mp (by
        rw [getPreviousEpoch_toNat, getPreviousEpoch_toNat]
        omega)
      refine .inr ⟨by omega, ?_, fun inPrevious => far (.inr ⟨by omega, ?_⟩)⟩
      · rw [TEq, coreSetAt_kept setup.window (Nat.le_refl _) rest (hi := (getCurrentEpoch y).toNat)
          (fun E low high => by omega) (Nat.le_refl _),
          eq_epoch_succ setup.twoSlots m before.symm] at inT
        exact inT
      · rwa [← same, ← previous_core setup.window toMid toLast head rest joined (by omega)]⟩)
    fun v _ mine => by
      rw [nil]
      exact apart_of_previous setup toMid toLast midEpoch ends (Finset.mem_filter.mp mine).2
  rw [depth] at moves shSum upSum
  have shares : ∑ v ∈ T, pinInflowShare y source v.toNat ≤
      pinLandingMass (epochsLater source k) source := by
    rw [sum_toNat_image _ (pinInflowShare y source)]
    exact shares_le (by omega) _
  have each := Finset.sum_le_sum fun v (inT : v ∈ T) => (moves v inT).1
  refine each.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite]
  have members : ∑ v ∈ T.filter (· ∈ own),
      pinMemberRise config (Nat.le_refl _) (epochsLater source k) source (k + 1) v.toNat ≤
        ∑ v ∈ held,
          pinMemberRise config (Nat.le_refl _) (epochsLater source k) source (k + 1) v.toNat :=
    Finset.sum_le_sum_of_subset fun v member => ownHeld (Finset.mem_filter.mp member).2
  simp only [driftMoves, ← heldEq]
  omega

/-- **A later core holds at most the source's entries, the admissions and the rises.** -/
theorem gains_core {k : ℕ}
    -- The window from the source runs to its `k`-th later epoch.
    (setup : Setup history (epochsLater source k))
    -- A run goes from the source through `mid` to `y`, and `updates` are its core updates to `mid`.
    {mid y : BeaconState preset .pq} {churn : ℕ} {updates : List (BeaconState preset .pq)}
    (toMid : Run config checks ⟨.pq, source⟩ ⟨.pq, mid⟩)
    (ledger : Run.CoreLedger (Nat.le_refl _) toMid mid churn updates)
    (toLast : Run config checks ⟨.pq, mid⟩ ⟨.pq, y⟩)
    -- `mid` is `k` epochs after the source, and `y` one epoch after `mid`.
    (midEpoch : (getCurrentEpoch mid).toNat = (getCurrentEpoch source).toNat + k)
    -- `y` is one epoch after `mid`.
    (ends : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1)
    -- Take any members of the core at `y`.
    (W : Finset ValidatorIndex) (sub : W ⊆ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y)) :
    -- What they gain over the source is within three terms.
    ∑ v ∈ W, (balanceAt y v.toNat -
        if v ∈ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) then
          balanceAt source v.toNat else 0) ≤
      coreEntryNext source + coreAdmittedSum config (Nat.le_refl _) updates +
        ∑ v ∈ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y),
          (toMid.append toLast).keyEndRise v.toNat := by
  classical
  set S := coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) with SEq
  set N := coreSetAt source (Nat.le_refl _) (getCurrentEpoch source + 1) with NEq
  set rise := fun v : ValidatorIndex => (toMid.append toLast).keyEndRise v.toNat with riseEq
  have entry : coreEntryNext source = ∑ v ∈ N \ S, balanceAt source v.toNat := by
    obtain ⟨⟨now, nowOk⟩, next, nextOk⟩ := sets_held (setup.sooner (early := epochsLater source 0)
      (by
        have : getCurrentEpoch (epochsLater source 0) = getCurrentEpoch source :=
          epochsLater_epoch (by have := setup.twoSlots; omega) rfl
        rw [this]) (by
        have : getCurrentEpoch (epochsLater source 0) = getCurrentEpoch source :=
          epochsLater_epoch (by have := setup.twoSlots; omega) rfl
        rw [this]; exact setup.call))
    simp only [coreEntryNext, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte, nowOk, nextOk,
      SEq, NEq, coreSetAt, Models.stake]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp
  -- A member of a chained core was in the source's next core, or an update admitted it.
  have chain : ∀ j ≤ updates.length, ∀ v ∈ chainRead config (Nat.le_refl _) source updates j,
      v ∈ N ∨ ∃ u ∈ updates,
        v ∈ updateWritten config (Nat.le_refl _) u \ updateRead (Nat.le_refl _) u := by
    intro j
    induction j with
    | zero => exact fun _ v member => .inl member
    | succ j ih =>
      intro le v member
      have lt : j < updates.length := le
      by_cases read : v ∈ updateRead (Nat.le_refl _) updates[j]
      · rw [ledger.readAt j lt] at read
        exact ih (by omega) v read
      · refine .inr ⟨updates[j], List.getElem_mem lt, Finset.mem_sdiff.mpr ⟨?_, read⟩⟩
        simpa [chainRead, List.getElem?_eq_getElem lt] using member
  have fromSource : ∀ v : ValidatorIndex,
      balanceAt y v.toNat ≤ balanceAt source v.toNat + rise v := fun v => by
    have path := (toMid.append toLast).effectiveAt_sub_eq_keyEnd (Nat.le_refl _) v.toNat
    have a : balanceAt source v.toNat = effectiveAt ⟨.pq, source⟩ v.toNat := rfl
    have b : balanceAt y v.toNat = effectiveAt ⟨.pq, y⟩ v.toNat := rfl
    simp only [riseEq]
    omega
  set A := W.filter fun v => v ∉ S ∧ v ∉ N with AEq
  have admitted : ∑ v ∈ A, (balanceAt y v.toNat - rise v) ≤
      coreAdmittedSum config (Nat.le_refl _) updates :=
    sum_le_counted (fun u => updateWritten config (Nat.le_refl _) u \ updateRead (Nat.le_refl _) u)
      updates _ A fun v member => by
        obtain ⟨inW, -, fresh⟩ := Finset.mem_filter.mp member
        have inT := sub inW
        rw [last_core setup.window setup.twoSlots ledger toLast (by omega)] at inT
        obtain ⟨u, listed, here⟩ := (chain _ (Nat.le_refl _) v inT).resolve_left fresh
        refine ⟨u, listed, here, ?_⟩
        obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp listed
        obtain ⟨m, input, -, -⟩ := ledger.onRun i h
        obtain ⟨after, computed, pre, post, joined, kept⟩ := input.validators_eq
        rw [effectiveBalanceNat_eq_balanceAt]
        have path := (post.append toLast).effectiveAt_sub_eq_keyEnd (Nat.le_refl _) v.toNat
        have part : (post.append toLast).keyEndRise v.toNat ≤ rise v := by
          simp only [riseEq]
          rw [joined, ← Run.append_assoc, Run.keyEndRise_append _ (post.append toLast)]
          exact Nat.le_add_left _ _
        have a : balanceAt updates[i] v.toNat = effectiveAt ⟨.pq, after⟩ v.toNat := by
          unfold balanceAt effectiveAt
          rw [kept]
        have b : balanceAt y v.toNat = effectiveAt ⟨.pq, y⟩ v.toNat := rfl
        omega
  have each : ∀ v ∈ W, (balanceAt y v.toNat - if v ∈ S then balanceAt source v.toNat else 0) ≤
      (if v ∈ N \ S then balanceAt source v.toNat else 0) +
        (if v ∈ A then balanceAt y v.toNat - rise v else 0) + rise v := fun v inW => by
    have whole := fromSource v
    by_cases old : v ∈ S
    · simp only [old, ↓reduceIte]
      omega
    by_cases next : v ∈ N
    · simp only [old, ↓reduceIte, Finset.mem_sdiff, next, not_false_eq_true, and_self]
      omega
    · have inA : v ∈ A := Finset.mem_filter.mpr ⟨inW, old, next⟩
      simp only [old, inA, ↓reduceIte]
      omega
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    entry]
  have one : ∑ v ∈ W.filter (· ∈ N \ S), balanceAt source v.toNat ≤
      ∑ v ∈ N \ S, balanceAt source v.toNat :=
    Finset.sum_le_sum_of_subset fun v member => (Finset.mem_filter.mp member).2
  have two : ∑ v ∈ W.filter (· ∈ A), (balanceAt y v.toNat - rise v) ≤
      ∑ v ∈ A, (balanceAt y v.toNat - rise v) :=
    Finset.sum_le_sum_of_subset fun v member => (Finset.mem_filter.mp member).2
  have three : ∑ v ∈ W, rise v ≤
      (coreSetAt y (Nat.le_refl _) (getCurrentEpoch y)).sum rise :=
    Finset.sum_le_sum_of_subset sub
  omega

/-- **What members of the source's core lose has four parts.**

They are the turnover, the booked exits, the popped stake and the members' own losses. -/
theorem losses_core {k : ℕ}
    -- The window from the source runs to its `k`-th later epoch.
    (setup : Setup history (epochsLater source k))
    -- The preset's maximum effective balances are whole increments.
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq)
    -- `epochsLater` is `k` epochs after the source.
    (epoch : (getCurrentEpoch (epochsLater source k)).toNat = (getCurrentEpoch source).toNat + k)
    -- A run goes from the source through `mid` to `y`, and `updates` are its core updates to `mid`.
    {mid y : BeaconState preset .pq} {churn : ℕ} {updates : List (BeaconState preset .pq)}
    (toMid : Run config checks ⟨.pq, source⟩ ⟨.pq, mid⟩)
    (ledger : Run.CoreLedger (Nat.le_refl _) toMid mid churn updates)
    (toLast : Run config checks ⟨.pq, mid⟩ ⟨.pq, y⟩)
    -- `mid` is `k` epochs after the source, and `y` one epoch after `mid`.
    (midEpoch : (getCurrentEpoch mid).toNat = (getCurrentEpoch source).toNat + k)
    -- `y` is one epoch after `mid`.
    (ends : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1)
    -- No honest validator is slashed at `y`.
    (clean : ∀ v ∈ J, (slashedFlagAt y v.toNat).getD false = false)
    -- Take any validators.
    (p : Finset ValidatorIndex)
    -- They are members of the source's core at its own epoch.
    (sub : p ⊆ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source)) :
    -- What they lose is within four terms.
    ∑ v ∈ p, (balanceAt source v.toNat -
        if v ∈ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) then
          balanceAt y v.toNat else 0) ≤
      coreTurnoverNext source + coreExitsWithin source (k + 1) +
        corePoppedSum config (Nat.le_refl _) updates +
        ∑ v ∈ p, coreMostLoss config J (Nat.le_refl _) source k v := by
  classical
  set S := coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) with SEq
  set N := coreSetAt source (Nat.le_refl _) (getCurrentEpoch source + 1) with NEq
  set T := coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) with TEq
  set X := (S ∩ N).filter fun v =>
    isActiveAt source (getCurrentEpoch source + UInt64.ofNat (k + 1)) v.toNat = false with XEq
  obtain ⟨⟨now, nowOk⟩, next, nextOk⟩ := sets_held (setup.sooner (early := epochsLater source 0)
    (by
      have : getCurrentEpoch (epochsLater source 0) = getCurrentEpoch source :=
        epochsLater_epoch (by have := setup.twoSlots; omega) rfl
      rw [this]) (by
      have : getCurrentEpoch (epochsLater source 0) = getCurrentEpoch source :=
        epochsLater_epoch (by have := setup.twoSlots; omega) rfl
      rw [this]; exact setup.call))
  have turnover : coreTurnoverNext source = ∑ v ∈ S \ N, balanceAt source v.toNat := by
    simp only [coreTurnoverNext, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte, nowOk,
      nextOk, SEq, NEq, coreSetAt, Models.stake]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp
  have exits : coreExitsWithin source (k + 1) = ∑ v ∈ X, balanceAt source v.toNat := by
    simp only [coreExitsWithin, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte, nowOk,
      nextOk, XEq, SEq, NEq, coreSetAt, Models.stake]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp [and_assoc]
  set most := coreMostLoss config J (Nat.le_refl _) source k with mostEq
  set P := p.filter fun v => ∃ u ∈ updates, v ∈ updatePopped config (Nat.le_refl _) u ∧
    balanceAt source v.toNat - balanceAt u v.toNat ≤ most v with PEq
  have popped : ∑ v ∈ P, (balanceAt source v.toNat - most v) ≤
      corePoppedSum config (Nat.le_refl _) updates :=
    sum_le_counted (updatePopped config (Nat.le_refl _)) updates _ P fun v member => by
      obtain ⟨-, u, listed, here, le⟩ := Finset.mem_filter.mp member
      exact ⟨u, listed, here, by rw [effectiveBalanceNat_eq_balanceAt]; omega⟩
  have each : ∀ v ∈ p, (balanceAt source v.toNat - if v ∈ T then balanceAt y v.toNat else 0) ≤
      (if v ∈ S \ N then balanceAt source v.toNat else 0) +
        (if v ∈ X then balanceAt source v.toNat else 0) +
        (if v ∈ P then balanceAt source v.toNat - most v else 0) + most v := fun v inP => by
    rcases member_cases (J := J) setup aligned params epoch toMid ledger toLast midEpoch ends
      (clean v) (sub inP) with out | ⟨inNext, gone⟩ | pops | ⟨inT, le⟩
    · have : v ∈ S \ N := Finset.mem_sdiff.mpr ⟨sub inP, out⟩
      simp only [this, ↓reduceIte]
      omega
    · have : v ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨sub inP, inNext⟩, gone⟩
      simp only [this, ↓reduceIte]
      omega
    · have : v ∈ P := Finset.mem_filter.mpr ⟨inP, pops⟩
      simp only [this, ↓reduceIte]
      omega
    · rw [← mostEq] at le
      rw [ite_eq_left inT]
      omega
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, turnover, exits]
  have one : ∑ v ∈ p.filter (· ∈ S \ N), balanceAt source v.toNat ≤
      ∑ v ∈ S \ N, balanceAt source v.toNat :=
    Finset.sum_le_sum_of_subset fun v member => (Finset.mem_filter.mp member).2
  have two : ∑ v ∈ p.filter (· ∈ X), balanceAt source v.toNat ≤
      ∑ v ∈ X, balanceAt source v.toNat :=
    Finset.sum_le_sum_of_subset fun v member => (Finset.mem_filter.mp member).2
  have three : ∑ v ∈ p.filter (· ∈ P), (balanceAt source v.toNat - most v) ≤
      ∑ v ∈ P, (balanceAt source v.toNat - most v) :=
    Finset.sum_le_sum_of_subset fun v member => (Finset.mem_filter.mp member).2
  omega

/-! ## The churn of the window's updates -/

/-- **Each core update before the `k`-th epoch end reads a churn of at most `driftChurn`.** -/
theorem limitsWithin_driftChurn {k : ℕ}
    -- The window from the source runs to its `k`-th later epoch.
    (setup : Setup history (epochsLater source k))
    (estimated : Estimated config (epochsLater source k) source)
    -- `epochsLater` is `k` epochs after the source.
    (epoch : (getCurrentEpoch (epochsLater source k)).toNat = (getCurrentEpoch source).toNat + k) :
    -- The bound holds at each update that a run makes before the last end.
    LimitsWithin config checks (epochsLater source k) source
      (driftChurn config (Nat.le_refl _) source k) := by
  classical
  intro x mid u run input toMid early
  refine Nat.le_min.mpr ⟨limitsWithin_pinCoreChurn setup run input toMid early, ?_⟩
  have shallow := setup.shallow
  unfold coreEntryLimitAt
  split
  swap
  · exact Nat.zero_le _
  rename_i limit computed
  obtain ⟨after, step, pre, post, -, kept⟩ := input.validators_eq
  have afterEpoch := input.after_epoch step
  obtain ⟨epochU, sets, -, -, -⟩ := input.facts (Nat.le_refl _)
  have sinceSource := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  dsimp only at sinceSource
  have wellFormed := setup.wellFormed pre
  have sized := (history.append pre).attestingSetsSized_of_lt (config := config)
    (by rw [setup.genesis.phase0]; decide)
  -- The churn is a share of the balance of the attesting set.
  obtain ⟨total, totalOk, -, rounded⟩ := getExitChurnLimit_ok_iff.mp computed
  obtain ⟨indices, checked, totalOk⟩ := bind_ok_iff.mp totalOk
  simp only [getActiveValidatorIndicesChecked, show Fork.pq ≤ Fork.pq from Nat.le_refl _,
    ↓reduceDIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at checked
  obtain ⟨set, readOk, rfl⟩ := checked
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  rw [sets, epochU] at readOk
  set A := set.members.toFinset.image UInt64.toNat with AEq
  have few : A.card ≤ config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat := by
    have length : set.members.length = set.core.data.size + set.orbit.data.size := by
      simp [AttestingSet.members_eq_mergeSort, List.length_mergeSort]
    have := sized (Nat.le_refl _) _ _ readOk
    have := List.toFinset_card_le set.members
    have : A.card ≤ set.members.toFinset.card := Finset.card_image_le
    omega
  -- Each member is active at the source, at the update's epoch.
  have active : ∀ i ∈ A, isActiveAt source (getCurrentEpoch mid) i = true := fun i member => by
    obtain ⟨v, inSet, rfl⟩ := Finset.mem_image.mp member
    have listed := List.mem_toFinset.mp inSet
    have found := Array.getElem?_eq_getElem
      (wellFormed.inRange (Nat.le_refl _) _ set readOk v listed)
    have here : isActiveAt mid (getCurrentEpoch mid) v.toNat = true :=
      isActiveAt_eq_true_iff.mpr ⟨_, found,
        wellFormed.active (Nat.le_refl _) _ set readOk v listed _ found⟩
    rw [← activeKept_of_chainSteps_of_pq pre.chainSteps (show Fork.izar ≤ Fork.pq by decide) _ (by
      have := setup.seedReach
      have := (getCurrentEpoch mid).toNat_lt
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      dsimp only
      omega) v.toNat]
    exact here
  have inside : ∀ i ∈ A, i < source.validators.data.size := fun i member => by
    obtain ⟨o, found, -⟩ := isActiveAt_eq_true_iff.mp (active i member)
    exact (Array.getElem?_eq_some_iff.mp found).1
  have present : ∀ i ∈ A, Present config ⟨.pq, source⟩ i
      ((getCurrentEpoch (epochsLater source k)).toNat + 1) := fun i member =>
    present_of_active setup sinceSource (by omega) (active i member)
  have depth : pinDepth (epochsLater source k) source - 1 = k + 1 := by
    unfold pinDepth
    omega
  have credits := shared_total setup estimated pre step (by omega) (by omega) A inside
    (fun i member {n} head rest v found => by
      have nEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
      dsimp only at nEpoch
      obtain ⟨w, read, later⟩ := (present i member).withdrawable setup.genesis history head
        (Nat.le_refl _) setup.delays setup.twoSlots (by omega)
      obtain rfl := Option.some.inj (found.symm.trans read)
      exact UInt64.lt_iff_toNat_lt.mp later)
    fun i member => not_charged setup ((present i member).mono (by omega))
  have own := Finset.sum_le_sum fun i (member : i ∈ A) =>
    gains_le setup (pre.snoc (.slot step)) (by dsimp only; omega) (inside i member)
      (Apart.of_short (by dsimp only; omega))
  have reached := Finset.sum_le_sum fun i (member : i ∈ A) =>
    (effective_le_reached (pre.snoc (.slot step)) (inside i member)).1
  simp only [Finset.sum_add_distrib] at reached
  have most := sum_le_top A inside few
  rw [depth] at credits own
  have all : ∑ i ∈ A, pinOwnGain (Nat.le_refl _) source
      (pinFloor config (Nat.le_refl _) (epochsLater source k) source) (k + 1) i ≤
        ∑ i ∈ Finset.range source.validators.data.size, pinOwnGain (Nat.le_refl _) source
          (pinFloor config (Nat.le_refl _) (epochsLater source k) source) (k + 1) i :=
    Finset.sum_le_sum_of_subset fun i member => Finset.mem_range.mpr (inside i member)
  have weight : Models.stake (fun v => balanceAt u v.toNat) set.members.toFinset ≤
      driftTotal config (Nat.le_refl _) source k := by
    have same : Models.stake (fun v => balanceAt u v.toNat) set.members.toFinset =
        ∑ i ∈ A, effectiveAt ⟨.pq, after⟩ i := by
      rw [AEq, ← sum_toNat_image _ fun i => effectiveAt ⟨.pq, after⟩ i]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold balanceAt effectiveAt
      rw [kept]
    rw [same]
    unfold driftTotal
    dsimp only
    omega
  rw [toNat_roundToIncrement rounded, UInt64.toNat_max, UInt64.toNat_div, totalEq]
  exact (Nat.sub_le _ _).trans (max_le_max (Nat.le_refl _)
    (Nat.div_le_div_right (max_le_max (Nat.le_refl _) weight)))

/-! ## From the cores to the stakes of a confirmed call -/

/-- The voters of fork choice that a PQ state reads are its core. -/
private theorem core_of_indices {s : BeaconState preset .pq} {indices : List ValidatorIndex}
    (read : getForkChoiceIndices s (Nat.le_refl _) = .ok indices) :
    coreSetAt s (Nat.le_refl _) (getCurrentEpoch s) = indices.toFinset := by
  obtain ⟨set, setOk, rfl⟩ := getForkChoiceIndices_cases (Nat.le_refl _) read
  unfold coreSetAt
  rw [setOk]

/-- A larger rise gives a larger bound on the rise of the proposer score. -/
theorem scoreRiseBound_mono {small large : ℕ} (le : small ≤ large) :
    scoreRiseBound preset config small ≤ scoreRiseBound preset config large := by
  unfold scoreRiseBound
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.div_le_div_right le) _))) _

omit [DecidablePred (· ∈ J)] in
/-- **What the source's core loses and the later core gains bound the drift at one state.**

`lost` bounds the losses of any honest members, and `gain` the gains of any later members. -/
theorem drift_of_parts {y : BeaconState preset .pq}
    -- Both registries fit 64-bit indices, and the source's sets name validators.
    (indexable : source.RegistryIndexable) (indexableLater : y.RegistryIndexable)
    (wellFormed : AttestingSetsWellFormed source)
    -- A run leads to `y`, where no honest validator is slashed.
    (run : Run config checks ⟨.pq, source⟩ ⟨.pq, y⟩)
    -- No honest validator is slashed at `y`.
    (clean : ∀ v ∈ J, (slashedFlagAt y v.toNat).getD false = false) {lost gain shift : ℕ}
    -- Honest members of the source's core lose at most `lost`.
    (losses : ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
      p ⊆ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) →
      ∑ v ∈ p, (balanceAt source v.toNat -
        if v ∈ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) then
          balanceAt y v.toNat else 0) ≤ lost)
    -- Members of the core at `y` gain at most `gain`.
    (gains : ∀ W ⊆ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y),
      ∑ v ∈ W, (balanceAt y v.toNat -
        if v ∈ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) then
          balanceAt source v.toNat else 0) ≤ gain)
    -- The excess `shift` pays for both and for the rise of the proposer score.
    (fits : 3 * lost + gain + scoreRiseBound preset config gain ≤ shift)
    -- Both proposer scores compute.
    (store : Store preset .pq) {score sourceScore : Gwei}
    -- The score at `y` computes.
    (scoreOk : computeProposerScore config y = .ok score)
    -- The score at the source computes.
    (sourceScoreOk : computeProposerScore config source = .ok sourceScore)
    -- Take any honest validators.
    (p : Finset ValidatorIndex) (honest : ∀ v ∈ p, v ∈ J) :
    -- The excess covers what their votes lose and what the score rises.
    3 * Models.stake (fun v => voterBalanceAt (config := config) store source v -
        voterBalanceAt (config := config) store y v) p +
      (score.toNat - sourceScore.toNat) ≤ shift ∧
    -- It also covers what any window rises.
    ∀ W : Finset ℕ,
      3 * Models.stake (fun v => voterBalanceAt (config := config) store source v -
          voterBalanceAt (config := config) store y v) p +
        windowRiseOn (config := config) store source y W +
          (score.toNat - sourceScore.toNat) ≤ shift := by
  classical
  obtain ⟨balancesS, balancesSOk⟩ := forkChoiceBalances_exists_of_computeProposerScore sourceScoreOk
  obtain ⟨balancesT, balancesTOk⟩ := forkChoiceBalances_exists_of_computeProposerScore scoreOk
  have pq : Fork.pq ≤ Fork.pq := Nat.le_refl _
  rcases EthLib.Consensus.Store.forkChoiceBalances_ok_cases balancesSOk with ⟨notPq, -⟩ |
    ⟨_, indicesS, indicesSOk, rfl⟩
  · exact absurd pq notPq
  rcases EthLib.Consensus.Store.forkChoiceBalances_ok_cases balancesTOk with ⟨notPq, -⟩ |
    ⟨_, indicesT, indicesTOk, rfl⟩
  · exact absurd pq notPq
  have coreS := core_of_indices indicesSOk
  have coreT := core_of_indices indicesTOk
  set S := coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) with SEq
  set T := coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) with TEq
  have none : ∀ {s : BeaconState preset .pq} {i : ℕ}, s.validators.data[i]? = none →
      balanceAt s i = 0 := fun out => by simp [balanceAt, out]
  -- The honest voters.
  have fall : Models.stake (fun v => voterBalanceAt (config := config) store source v -
      voterBalanceAt (config := config) store y v) p ≤ lost := by
    refine le_trans ?_ (losses (p.filter (· ∈ S)) (fun v member =>
      honest v (Finset.mem_filter.mp member).1) fun v member => (Finset.mem_filter.mp member).2)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun v inP => ?_
    simp only [voterBalanceAt, balancesSOk, balancesTOk, Except.toOption, Option.getD_some]
    by_cases counted : v ∈ ((unslashedBalancesOf source (some indicesS)).map (·.1)).toFinset
    swap
    · rw [ite_eq_right counted, Nat.zero_sub]
      exact Nat.zero_le _
    obtain ⟨_, -, -, listed⟩ := EthLib.Consensus.Store.mem_unslashedBalancesOf indexable
      (List.mem_toFinset.mp counted)
    have inS : v ∈ S := by
      rw [coreS]
      exact List.mem_toFinset.mpr listed
    rw [ite_eq_left counted, ite_eq_left inS]
    refine Nat.sub_le_sub_left ?_ _
    by_cases inT : v ∈ T
    swap
    · rw [ite_eq_right inT]
      exact Nat.zero_le _
    rw [ite_eq_left inT]
    cases found : y.validators.data[v.toNat]? with
    | none =>
      rw [none found]
      exact Nat.zero_le _
    | some w =>
      have unslashed : w.slashed = false := by
        simpa [slashedFlagAt, found] using clean v (honest v inP)
      rw [ite_eq_left (List.mem_toFinset.mpr (mem_unslashedBalancesOf_of_mem found unslashed
        (List.mem_toFinset.mp (coreT ▸ inT))))]
  -- The proposer score.
  have scoreLe : score.toNat - sourceScore.toNat ≤ scoreRiseBound preset config gain := by
    refine score_sub_le scoreOk sourceScoreOk ?_
    simp only [scoreStake, scoreBalances, ↓reduceDIte, indicesSOk, indicesTOk,
      show Fork.pq ≤ Fork.pq from Nat.le_refl _]
    set US := ((unslashedBalancesOf source (some indicesS)).map (·.1)).toFinset
    set UT := ((unslashedBalancesOf y (some indicesT)).map (·.1)).toFinset
    have facts : ∀ v ∈ UT, v ∈ T ∧ (v ∈ S → v ∈ US) := fun v member => by
      obtain ⟨w, found, unslashed, listed⟩ := EthLib.Consensus.Store.mem_unslashedBalancesOf
        indexableLater (List.mem_toFinset.mp member)
      refine ⟨by rw [coreT]; exact List.mem_toFinset.mpr listed, fun inS => ?_⟩
      have listedS := List.mem_toFinset.mp (coreS ▸ inS)
      obtain ⟨set, setOk, same⟩ := getForkChoiceIndices_cases (Nat.le_refl _) indicesSOk
      have inMembers : v ∈ set.members := by
        rw [same] at listedS
        simp only [AttestingSet.members_eq_mergeSort]
        exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ listedS)
      have foundS := Array.getElem?_eq_getElem
        (wellFormed.inRange (Nat.le_refl _) _ set setOk v inMembers)
      refine List.mem_toFinset.mpr (mem_unslashedBalancesOf_of_mem foundS ?_ listedS)
      by_contra marked
      obtain ⟨w', found', marked'⟩ :=
        run.slashedPersistence v.toNat _ foundS (Bool.not_eq_false _ ▸ marked)
      have found' : y.validators.data[v.toNat]? = some w' := found'
      rw [found] at found'
      obtain rfl := Option.some.inj found'
      simp [unslashed] at marked'
    have more := gains UT fun v member => (facts v member).1
    have kept : ∑ v ∈ UT, (if v ∈ S then balanceAt source v.toNat else 0) ≤
        Models.stake (fun v => balanceAt source v.toNat) US := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset fun v member => by
        obtain ⟨inU, inS⟩ := Finset.mem_filter.mp member
        exact (facts v inU).2 inS
    have split : Models.stake (fun v => balanceAt y v.toNat) UT ≤
        ∑ v ∈ UT, (if v ∈ S then balanceAt source v.toNat else 0) +
          ∑ v ∈ UT, (balanceAt y v.toNat - if v ∈ S then balanceAt source v.toNat else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by omega
    omega
  refine ⟨by omega, fun W => ?_⟩
  -- The window.
  have windowLe : windowRiseOn (config := config) store source y W ≤ gain := by
    refine le_trans ?_ (gains (T.filter (·.toNat ∈ W)) (Finset.filter_subset _ _))
    set f : ℕ → ℕ := fun i => windowBalanceAt (config := config) store y i -
      windowBalanceAt (config := config) store source i with fEq
    have value : ∀ (s : BeaconState preset .pq) (indices : List ValidatorIndex),
        getForkChoiceIndices s pq = .ok indices → ∀ i,
        windowBalanceAt (config := config) store s i =
          if ∃ v ∈ indices, v.toNat = i then balanceAt s i else 0 := fun s indices read i => by
      simp [windowBalanceAt, read, Except.toOption]
    calc windowRiseOn (config := config) store source y W
        ≤ ∑ i ∈ (T.filter (·.toNat ∈ W)).image UInt64.toNat, f i := by
          refine Finset.sum_le_sum_of_ne_zero fun i inW ne => ?_
          rw [value y _ indicesTOk] at ne
          by_cases counted : ∃ v ∈ indicesT, v.toNat = i
          · obtain ⟨v, listed, rfl⟩ := counted
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
              ⟨by rw [coreT]; exact List.mem_toFinset.mpr listed, inW⟩)
          · rw [ite_eq_right counted, Nat.zero_sub] at ne
            exact absurd rfl ne
      _ = ∑ v ∈ T.filter (·.toNat ∈ W), f v.toNat := (sum_toNat_image _ f).symm
      _ ≤ _ := Finset.sum_le_sum fun v member => by
          simp only [fEq]
          rw [value y _ indicesTOk, value source _ indicesSOk]
          have now : (if ∃ w ∈ indicesT, w.toNat = v.toNat then balanceAt y v.toNat else 0) ≤
              balanceAt y v.toNat := by split <;> omega
          by_cases inS : v ∈ S
          · rw [ite_eq_left inS, ite_eq_left (c := ∃ w ∈ indicesS, w.toNat = v.toNat)
              ⟨v, List.mem_toFinset.mp (coreS ▸ inS), rfl⟩]
            omega
          · rw [ite_eq_right inS]
            omega
  omega

/-! ## The bounds -/

/-- **A run to a state `k + 1` epochs after the source has a window and an update ledger.** -/
private theorem window_of_run
    -- A run leads from the genesis state `g` to the source.
    (history : Run config checks g ⟨.pq, source⟩) (genesis : Genesis config checks g)
    -- The caps of the forks are in order, and activation is within the first of them.
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring window, the hysteresis bands and the upgrade delays fit.
    (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    -- An epoch has two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The randao mixes of the window stay apart.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The facts of the estimate hold.
    (facts : DriftFacts config source)
    -- A run leads from the source to `y`.
    {y : BeaconState preset .pq} (run : Run config checks ⟨.pq, source⟩ ⟨.pq, y⟩) {k : ℕ}
    -- The end is in the epoch `k + 1` after the source's.
    (ends : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1)
    -- The state is at most four epochs after the source.
    (few : k ≤ 3) :
    -- The estimates apply to that window.
    ∃ (_ : Setup history (epochsLater source k)) (mid : BeaconState preset .pq)
      (toMid : Run config checks ⟨.pq, source⟩ ⟨.pq, mid⟩)
      (_ : Run config checks ⟨.pq, mid⟩ ⟨.pq, y⟩)
      (churn : ℕ) (updates : List (BeaconState preset .pq)),
      Estimated config (epochsLater source k) source ∧
      (getCurrentEpoch (epochsLater source k)).toNat = (getCurrentEpoch source).toNat + k ∧
      (getCurrentEpoch mid).toNat = (getCurrentEpoch source).toNat + k ∧
      Run.CoreLedger (Nat.le_refl _) toMid mid churn updates ∧
      -- One entry budget pays for the entrants and, twice, for the members that they displace.
      coreAdmittedSum config (Nat.le_refl _) updates +
        2 * corePoppedSum config (Nat.le_refl _) updates ≤
          driftBudget config (Nat.le_refl _) source k := by
  obtain ⟨seed, delay, vector, quotient, narrow, room⟩ := facts
  obtain ⟨⟨f, mid⟩, toMid, toLast, midEpoch, -⟩ :=
    Run.exists_epoch_split run ((getCurrentEpoch source).toNat + k) (by dsimp only; omega)
      (by dsimp only; omega)
  obtain rfl : f = .pq := fork_eq_pq_of_le (fork_le_of_chainSteps toMid.chainSteps)
  dsimp only at midEpoch
  have later : getCurrentEpoch (epochsLater source k) = getCurrentEpoch mid :=
    epochsLater_epoch (by omega) midEpoch
  have epoch : (getCurrentEpoch (epochsLater source k)).toNat =
      (getCurrentEpoch source).toNat + k := by rw [later, midEpoch]
  have setup : Setup history (epochsLater source k) :=
    { genesis, caps, activation, order, window, bands, delays, twoSlots, apart
      delay := by omega
      seed := by omega
      vector := by omega
      seedReach := by omega
      delayReach := by omega
      vectorReach := by omega
      positive := history.epoch_pos_of_altair genesis (show Fork.altair ≤ Fork.pq by decide)
      call := by omega
      shallow := by omega
      within := fun z ⟨reach⟩ inWindow => by
        -- The registry grows by at most the deposits of three epochs.
        have fork : z.fork = .pq := fork_eq_pq_of_le (fork_le_of_chainSteps reach.chainSteps)
        have grown := (run_validators_size_le_of_gloas (by decide : Fork.glamsterdam ≤ Fork.pq)
          reach (by rw [fork]; exact Nat.le_refl _)).2
        dsimp only at grown
        exact grown.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans room) }
  have estimated : Estimated config (epochsLater source k) source :=
    ⟨by unfold pinDepth; omega, quotient, narrow⟩
  have limited := limitsWithin_driftChurn setup estimated epoch
  obtain ⟨updates, ledger, -, -⟩ := Run.coreLedger_of_genesis caps window.lookahead window.three
    (Nat.le_refl _) genesis (fun _ => order) history toMid
  have length := ledger.length
  have spent := ledger.popped
  have limits : coreEntryLimitSum config updates ≤
      k * driftChurn config (Nat.le_refl _) source k := by
    have count : updates.length = k := by omega
    refine (List.sum_le_length_nsmul _ (driftChurn config (Nat.le_refl _) source k)
      fun limit member => ?_).trans (by simp [count])
    obtain ⟨u, listed, rfl⟩ := List.mem_map.mp member
    obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp listed
    obtain ⟨m, input, mEpoch, reach⟩ := ledger.onRun j bound
    have mNat := congrArg UInt64.toNat mEpoch
    have epochJ := ledger.epochAt j bound
    exact limited toMid input reach (by omega)
  refine ⟨setup, mid, toMid, toLast, _, updates, estimated, epoch, midEpoch, ledger, ?_⟩
  unfold driftBudget entryBudget
  rw [Nat.add_sub_cancel]
  omega

/-- **The drift of a confirmed call's stakes is within `driftBound`.**

The source is a PQ state that a run from genesis reaches.

The premises are facts of the preset and of the configuration, as on mainnet and minimal. -/
theorem runDriftReserve_driftBound
    -- A run leads from the genesis state `g` to the source.
    (history : Run config checks g ⟨.pq, source⟩) (genesis : Genesis config checks g)
    -- The caps of the forks are in order, and activation is within the first of them.
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring window, the hysteresis bands and the upgrade delays fit.
    (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    -- An epoch has two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The randao mixes of the window stay apart.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The preset's maximum effective balances are whole increments.
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq) :
    -- The reserve asks only for states where no validator of `J` is slashed.
    RunDriftReserve (config := config) (checks := checks) (J := J) source
      (driftBound config J source) := by
  classical
  intro store y score sourceScore _ ⟨run⟩ gap clean scoreOk sourceScoreOk p honest
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have wellFormed := AttestingSetsWellFormed.of_run_of_lt window.seedRoom history early
  have indexable := (history.invariant genesis.invariant).registryIndexable
  have indexableLater := ((history.append run).invariant genesis.invariant).registryIndexable
  suffices parts : ∃ lost gain, (∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
      p ⊆ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) →
      ∑ v ∈ p, (balanceAt source v.toNat -
        if v ∈ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) then
          balanceAt y v.toNat else 0) ≤ lost) ∧
      (∀ W ⊆ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y),
        ∑ v ∈ W, (balanceAt y v.toNat -
          if v ∈ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) then
            balanceAt source v.toNat else 0) ≤ gain) ∧
      3 * lost + gain + scoreRiseBound preset config gain ≤ driftBound config J source by
    obtain ⟨lost, gain, losses, gains, fits⟩ := parts
    obtain ⟨alone, joint⟩ := drift_of_parts indexable indexableLater wellFormed run clean losses
      gains fits store scoreOk sourceScoreOk p honest
    exact ⟨alone, fun W _ _ => joint W⟩
  unfold driftBound
  simp only [show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte]
  split
  swap
  · -- Without the facts each core weighs at most its seats at the cap.
    have weighs : ∀ (s : BeaconState preset .pq) (_ : Run config checks g ⟨.pq, s⟩)
        (W : Finset ValidatorIndex), W ⊆ coreSetAt s (Nat.le_refl _) (getCurrentEpoch s) →
        ∑ v ∈ W, balanceAt s v.toNat ≤
          config.CORE_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
      intro s reach W sub
      have capped := reach.effectiveBalance_le_capBoundAt genesis caps fun _ => order
      refine (Finset.sum_le_card_nsmul _ _ _ fun v _ =>
        balanceAt_le_pq caps (Nat.le_refl _) capped v.toNat).trans ?_
      refine Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans ?_)
      unfold coreSetAt
      split
      · rename_i set read
        have := ((reach.attestingSetsSized_of_lt (config := config) early) (Nat.le_refl _) _ _
          read).1
        have := List.toFinset_card_le set.core.data.toList
        simp only [Array.length_toList] at this
        omega
      · exact Nat.zero_le _
    refine ⟨_, _, fun p _ sub => (Finset.sum_le_sum fun v _ => Nat.sub_le _ _).trans
      (weighs source history p sub), fun W sub =>
        (Finset.sum_le_sum fun v _ => Nat.sub_le _ _).trans
          (weighs y (history.append run) W sub), ?_⟩
    omega
  rename_i facts
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at low
  by_cases same : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat
  · -- Within the source's epoch the core and its balances stay.
    have core : coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) =
        coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) := by
      rw [UInt64.toNat_inj.mp same]
      exact coreSetAt_kept window (Nat.le_refl _) run (hi := (getCurrentEpoch y).toNat)
        (fun E low high => by omega) (Nat.le_refl _)
    have balances : ∀ i, balanceAt y i = balanceAt source i := fun i => by
      have path := run.effectiveAt_sub_eq_keyEnd (Nat.le_refl _) i
      obtain ⟨rises, falls⟩ := keyEnd_zero run (by dsimp only; omega) i
      have a : balanceAt source i = effectiveAt ⟨.pq, source⟩ i := rfl
      have b : balanceAt y i = effectiveAt ⟨.pq, y⟩ i := rfl
      omega
    refine ⟨0, 0, fun p _ sub => ?_, fun W sub => ?_, ?_⟩
    · refine le_of_eq (Finset.sum_eq_zero fun v member => ?_)
      rw [core, ite_eq_left (sub member), balances, Nat.sub_self]
    · refine le_of_eq (Finset.sum_eq_zero fun v member => ?_)
      rw [core] at sub
      rw [ite_eq_left (sub member), balances, Nat.sub_self]
    · refine le_trans ?_ (Finset.le_sup (f := fun k => driftAt config J (Nat.le_refl _) source k)
        (Finset.mem_range.mpr (by decide : 0 < 4)))
      unfold driftAt
      have := scoreRiseBound_mono (preset := preset) (config := config) (Nat.zero_le
        (coreEntryNext source + driftBudget config (Nat.le_refl _) source 0 +
          driftMoves config (Nat.le_refl _) source 0))
      dsimp only
      omega
  -- The state is `k + 1` epochs after the source.
  obtain ⟨k, ends⟩ : ∃ k, (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1 :=
    ⟨(getCurrentEpoch y).toNat - (getCurrentEpoch source).toNat - 1, by omega⟩
  obtain ⟨setup, mid, toMid, toLast, churn, updates, estimated, epoch, midEpoch, ledger, budget⟩ :=
    window_of_run history genesis caps activation order window bands delays twoSlots apart facts run
      ends (by omega)
  have limited := limitsWithin_driftChurn setup estimated epoch
  have rises := rises_le setup estimated limited epoch toMid toLast midEpoch ends
  have own : ∀ p : Finset ValidatorIndex, (∀ v ∈ p, v ∈ J) →
      p ⊆ coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) →
      ∑ v ∈ p, coreMostLoss config J (Nat.le_refl _) source k v ≤
        ∑ v ∈ (coreSetAt source (Nat.le_refl _) (getCurrentEpoch source)).filter (· ∈ J),
          coreMostLoss config J (Nat.le_refl _) source k v := fun p honest sub =>
    Finset.sum_le_sum_of_subset fun v member =>
      Finset.mem_filter.mpr ⟨sub member, honest v member⟩
  refine ⟨_, _, fun p honest sub => (losses_core (J := J) setup aligned params epoch toMid ledger
    toLast midEpoch ends clean p sub).trans (Nat.add_le_add_left (own p honest sub) _),
    fun W sub => (gains_core setup toMid ledger toLast midEpoch ends W sub).trans
      (Nat.add_le_add_left rises _), ?_⟩
  refine le_trans ?_ (Finset.le_sup (f := fun k => driftAt config J (Nat.le_refl _) source k)
    (Finset.mem_range.mpr (by omega : k < 4)))
  have score := scoreRiseBound_mono (preset := preset) (config := config)
    (show coreEntryNext source + coreAdmittedSum config (Nat.le_refl _) updates +
      driftMoves config (Nat.le_refl _) source k ≤ coreEntryNext source +
        driftBudget config (Nat.le_refl _) source k + driftMoves config (Nat.le_refl _) source k
      by omega)
  unfold driftAt
  dsimp only
  omega

/-- **An attesting set of the next three epochs lacks at most `coreOmitted` of the source's core.**

The premises are those of `runDriftReserve_driftBound`. -/
theorem runCoreOmittedWithin_coreOmitted
    -- A run leads from the genesis state `g` to the source.
    (history : Run config checks g ⟨.pq, source⟩) (genesis : Genesis config checks g)
    -- The caps of the forks are in order, and activation is within the first of them.
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring window, the hysteresis bands and the upgrade delays fit.
    (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    -- An epoch has two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The randao mixes of the window stay apart.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The preset's maximum effective balances are whole increments.
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq) :
    -- The bound asks only for states where no validator of `J` is slashed.
    RunCoreOmittedWithin config checks J source (coreOmitted config J source) := by
  classical
  intro y ⟨run⟩ gap clean _ now nowOk
  set S := coreSetAt source (Nat.le_refl _) (getCurrentEpoch source) with SEq
  have core : now.core.data.toList.toFinset = S := by
    rw [SEq]
    unfold coreSetAt
    rw [nowOk]
  rw [core]
  -- An omitted member is outside the later core.
  set p := S.filter fun v => v ∉ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) with pEq
  have start := RingHolds.of_lt (by rw [genesis.phase0]; decide) g.state
    (getCurrentEpoch g.state).toNat
  obtain ⟨final, finalOk⟩ := ((history.append run).ringHolds window.lookahead window.three
    start).held_current (Nat.le_refl _)
  have outside : S.filter (fun v => v ∉ getActiveValidatorIndices y (getCurrentEpoch y)) ⊆ p :=
    fun v member => by
      obtain ⟨inS, out⟩ := Finset.mem_filter.mp member
      refine Finset.mem_filter.mpr ⟨inS, fun held => out ?_⟩
      unfold coreSetAt at held
      rw [finalOk] at held
      exact (mem_getActiveValidatorIndices_of_held (Nat.le_refl _) finalOk).mpr
        (.inl (List.mem_toFinset.mp held))
  refine (Finset.sum_le_sum_of_subset outside).trans ?_
  unfold coreOmitted
  simp only [show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte, ← SEq]
  split
  swap
  · exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rename_i facts
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at low
  by_cases same : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat
  · -- Within the source's epoch the core stays.
    have kept : coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) = S := by
      rw [UInt64.toNat_inj.mp same]
      exact coreSetAt_kept window (Nat.le_refl _) run (hi := (getCurrentEpoch y).toNat)
        (fun E low high => by omega) (Nat.le_refl _)
    have empty : p = ∅ := Finset.filter_eq_empty_iff.mpr fun v inS out => out (kept ▸ inS)
    rw [empty, Finset.sum_empty]
    exact Nat.zero_le _
  -- The state is `k + 1` epochs after the source.
  obtain ⟨k, ends⟩ : ∃ k, (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1 :=
    ⟨(getCurrentEpoch y).toNat - (getCurrentEpoch source).toNat - 1, by omega⟩
  obtain ⟨setup, mid, toMid, toLast, churn, updates, -, epoch, midEpoch, ledger, budget⟩ :=
    window_of_run history genesis caps activation order window bands delays twoSlots apart facts run
      ends (by omega)
  have lost := losses_core (J := J) setup aligned params epoch toMid ledger toLast midEpoch ends
    clean p (Finset.filter_subset _ _)
  have whole : ∑ v ∈ p, (balanceAt source v.toNat -
      if v ∈ coreSetAt y (Nat.le_refl _) (getCurrentEpoch y) then balanceAt y v.toNat else 0) =
        ∑ v ∈ p, balanceAt source v.toNat := Finset.sum_congr rfl fun v member => by
    rw [ite_eq_right (Finset.mem_filter.mp member).2, Nat.sub_zero]
  have most : ∑ v ∈ p, coreMostLoss config J (Nat.le_refl _) source k v ≤
      ∑ v ∈ S, coreMostLoss config J (Nat.le_refl _) source k v :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [whole] at lost
  refine le_trans ?_ (Finset.le_sup (f := fun k => coreTurnoverNext source +
    coreExitsWithin source (k + 1) + driftBudget config (Nat.le_refl _) source k / 2 +
      ∑ v ∈ S, coreMostLoss config J (Nat.le_refl _) source k v)
        (Finset.mem_range.mpr (by omega : k < 3)))
  omega

end EthLib.Consensus.PinMove
