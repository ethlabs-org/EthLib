module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveWindow
import EthLib.Consensus.Proofs.AttestingSetUpdate
import EthLib.Consensus.Proofs.UpgradeAttestingSets
import EthLib.Consensus.Proofs.Transition.AttestingSetsCounted
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
import EthLib.Consensus.Proofs.Transition.OrbitSizes
import Batteries.Data.UInt

/-!
# The orbit factor of the sets in the window

`fin` holds three attesting sets, and `pinScale` reads their orbit factors.

A set that an epoch end of the window writes draws its orbit from the validators active in `fin`.

So `pinTopScale` bounds the orbit factor of every set that the window reads.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- Each set of an epoch from `low` to `high` has at most `most` candidates for its orbit. -/
private def Drawn (most low high : ℕ) (state : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork) (t : Epoch) (set : AttestingSet preset), low ≤ t.toNat → t.toNat ≤ high →
    getAttestingSet state pq t = .ok set →
      set.orbitCandidateCount.toNat ≤ most

private theorem Drawn.of_kept {state after : BeaconState preset fork} {most low high : ℕ}
    (sets : SetsKept state after) (drawn : Drawn most low high state) :
    Drawn most low high after := fun pq t set above below read =>
  drawn pq t set above below (by rw [← sets.getAttestingSet_eq pq]; exact read)

/-- The update of the sets draws the new orbit from validators active at its epoch. -/
private theorem Drawn.of_update {state after : BeaconState preset fork} {most low high : ℕ}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after)
    (few : ∀ t : Epoch, low ≤ t.toNat → t.toNat ≤ high → ∀ candidates : List ValidatorIndex,
      getAttestingCandidates state t = .ok candidates → candidates.length ≤ most)
    (drawn : Drawn most low high state) : Drawn most low high after := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk
  intro pq' t set above below read
  rcases getAttestingSet_of_writeCircular (late := pq') ringOk writtenEpoch read with
    ⟨rfl, rfl⟩ | old
  · exact (computeAttestingSet_count_le writtenOk).trans
      (few t above below candidates candidatesOk)
  · exact drawn pq' t set above below old

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- Each validator active in the window from the second epoch after `fin` counts as active. -/
private theorem window_of_active (setup : Setup history state) {t : Epoch}
    (above : (getCurrentEpoch fin).toNat + 2 ≤ t.toNat)
    (below : t.toNat ≤ (getCurrentEpoch state).toNat + 1) {i : ℕ}
    (active : isActiveAt fin t i = true) : i ∈ pinWindowActive state fin := by
  obtain ⟨v, found, live⟩ := isActiveAt_eq_true_iff.mp active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  have began := UInt64.le_iff_toNat_le.mp live.1
  have before := UInt64.lt_iff_toNat_lt.mp live.2
  have one := getCurrentEpoch_succ_lt_farFuture setup.twoSlots state
  have two := getCurrentEpoch_succ_lt_farFuture setup.twoSlots fin
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have endNat : (getCurrentEpoch state + 1).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have nextNat : (getCurrentEpoch fin + 1).toNat = (getCurrentEpoch fin).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, ?_⟩
  simp only [pinUpcomingAt, found, Option.any_some, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, endNat, nextNat]
  exact .inr ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

/-- Every set that the window writes draws its orbit from the validators active in `fin`. -/
private theorem drawn_run (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y)
    (near : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch fin).toNat + 3) :
    Drawn (pinWindowActive state fin).card ((getCurrentEpoch fin).toNat + 2)
      ((getCurrentEpoch state).toNat + 1) y.state := by
  induction run with
  | nil =>
    -- `fin` holds no set of these epochs.
    intro pq t set above _ read
    have holds := history.ringHolds setup.window.lookahead setup.window.three
      (.of_lt (by rw [setup.genesis.phase0]; decide) _ _)
    have window := (holds pq t).mp ⟨set, read⟩
    exact absurd window.2 (by dsimp only; omega)
  | @snoc m z pre step ih =>
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have prior := ih (by omega)
    have pqM := Setup.pq pre
    cases step with
    | block engine signed due computed =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at sets
      exact prior.of_kept sets
    | slot computed =>
      obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pqM computed
      obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
      have cached : Drawn _ _ _ run.cached := prior.of_kept (by rw [cachedEq]; exact .of_eq)
      suffices epoched : Drawn _ _ _ run.epoched from
        epoched.of_kept (after := run.result) .of_eq
      obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
      swap
      · exact same ▸ cached
      have altair : .altair ≤ m.fork := Nat.le_trans (by decide) pqM
      obtain ⟨before, next, head, updated, tail⟩ :=
        processEpoch_cut .attestingSetUpdate epochedOk
      have headSets : SetsKept run.cached before :=
        head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
          fun k member _ _ ok => setsKept_epochStage (fun same => by
            subst same; exact absurd member (by decide)) ok
      have tailSets : SetsKept next run.epoched :=
        tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
          fun k member _ _ ok => setsKept_epochStage (fun same => by
            subst same; exact absurd member (by decide)) ok
      have edge := EpochStage.action_cases.mp updated
      simp only [EpochStage.Edge, pqM, ↓reduceDIte] at edge
      refine ((cached.of_kept headSets).of_update edge ?_).of_kept tailSets
      -- The candidates are active at the set's epoch, in this state and so in `fin`.
      intro t above below candidates candidatesOk
      obtain ⟨distinct, facts⟩ := getAttestingCandidates_spec candidatesOk
      have keptHead := (stepKeeps_epochTrace altair head).2
      have epochC : getCurrentEpoch run.cached = getCurrentEpoch m.state := by
        rw [cachedEq]; rfl
      have seed := setup.seed
      have shallow := setup.shallow
      have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      dsimp only at fm
      have inside : (candidates.map UInt64.toNat).toFinset ⊆ pinWindowActive state fin := by
        intro i member
        obtain ⟨v, listed, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
        obtain ⟨w, found, live, -⟩ := facts v listed
        have active : isActiveAt before t v.toNat = true :=
          isActiveAt_eq_true_iff.mpr ⟨w, found, live⟩
        have bound := t.toNat_lt
        rw [keptHead.2 t (by
          rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, epochC]; omega) v.toNat]
          at active
        have atM : isActiveAt m.state t v.toNat = true := by
          rw [cachedEq] at active
          exact active
        rw [activeKept_of_chainSteps_of_pq pre.chainSteps (show Fork.izar ≤ Fork.pq by decide) t
          (by rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]; dsimp only; omega) v.toNat]
          at atM
        exact window_of_active setup above below atM
      have card := Finset.card_le_card inside
      rwa [List.toFinset_card_of_nodup (distinct.map fun _ _ same => UInt64.toNat_inj.mp same),
        List.length_map] at card

/-- **Each recent set that the window reads has an orbit factor of at most `pinTopScale`.** -/
theorem uplift_le_topScale (setup : Setup history state) {m : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ m)
    (early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch state).toNat)
    (late : .pq ≤ m.fork) {t : Epoch} {set : AttestingSet preset}
    (recent : t = getPreviousEpoch m.state ∨ t = getCurrentEpoch m.state)
    (read : getAttestingSet m.state late t = .ok set) (seats : 0 < set.orbit.data.size) :
    set.orbitCandidateCount.toNat ≤
      pinTopScale config (Nat.le_refl _) state fin * set.orbit.data.size := by
  have shallow := setup.shallow
  have positive := setup.positive
  have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at fm
  have previous := getPreviousEpoch_toNat m.state
  have tNat : (getCurrentEpoch m.state).toNat ≤ t.toNat + 1 ∧
      t.toNat ≤ (getCurrentEpoch m.state).toNat := by
    rcases recent with rfl | rfl <;> omega
  by_cases old : t.toNat ≤ (getCurrentEpoch fin).toNat + 1
  · -- `fin` holds this set, and a member of its orbit has at least this factor.
    have kept := Run.getAttestingSet_kept setup.window.lookahead setup.window.three run
      (Nat.le_refl _) late (hi := (getCurrentEpoch m.state).toNat) (e := t)
      (fun E low high => by dsimp only at low; omega) (Nat.le_refl _)
    rw [read] at kept
    have listed : t ∈ [getPreviousEpoch fin, getCurrentEpoch fin, getCurrentEpoch fin + 1] := by
      have finPrevious := getPreviousEpoch_toNat fin
      have small := (getCurrentEpoch m.state).toNat_lt
      have cases : t.toNat = (getPreviousEpoch fin).toNat ∨
          t.toNat = (getCurrentEpoch fin).toNat ∨
          t.toNat = (getCurrentEpoch fin + 1).toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_one]
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases cases with same | same | same
      · exact .inl (UInt64.toNat_inj.mp same)
      · exact .inr (.inl (UInt64.toNat_inj.mp same))
      · exact .inr (.inr (UInt64.toNat_inj.mp same))
    have inside := (setup.wellFormed .nil).inRange (Nat.le_refl _) t set kept.symm
      set.orbit.data[0] (by
        rw [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
        exact .inr (by simp))
    refine (le_pinScale listed kept.symm (i := set.orbit.data[0].toNat)
      (by rw [UInt64.ofNat_toNat]; simp)).trans (Nat.mul_le_mul_right _ ?_)
    refine (Finset.le_sup (f := pinScale (Nat.le_refl _) fin)
      (Finset.mem_range.mpr inside)).trans ?_
    exact Nat.le_max_left _ _
  · -- The window writes this set, from the validators active in `fin`.
    have count := drawn_run setup run (by omega) late t set (by omega) (by omega) read
    have size := ((history.append run).orbitSizes (by rw [setup.genesis.phase0]; decide)
      late t set read).2
    have second : ((pinWindowActive state fin).card + config.ORBIT_SIZE.toNat - 1) /
        config.ORBIT_SIZE.toNat ≤ pinTopScale config (Nat.le_refl _) state fin :=
      Nat.le_max_right _ _
    have first : 1 ≤ pinTopScale config (Nat.le_refl _) state fin ∨
        (pinWindowActive state fin).card = 0 := by
      rcases Nat.eq_zero_or_pos (pinWindowActive state fin).card with none | some
      · exact .inr none
      · refine .inl (le_trans ?_ second)
        exact Nat.div_pos (by omega) (by omega)
    by_cases full : config.ORBIT_SIZE.toNat ≤ set.orbitCandidateCount.toNat
    · rw [Nat.min_eq_left full] at size
      rw [size]
      refine count.trans (le_trans ?_ (Nat.mul_le_mul_right _ second))
      have split := Nat.div_add_mod
        ((pinWindowActive state fin).card + config.ORBIT_SIZE.toNat - 1) config.ORBIT_SIZE.toNat
      have rest := Nat.mod_lt ((pinWindowActive state fin).card + config.ORBIT_SIZE.toNat - 1)
        (by omega : 0 < config.ORBIT_SIZE.toNat)
      rw [Nat.mul_comm] at split
      omega
    · rw [Nat.min_eq_right (by omega)] at size
      rcases first with one | none
      · rw [size]
        exact Nat.le_mul_of_pos_left _ one
      · omega

end EthLib.Consensus.PinMove
