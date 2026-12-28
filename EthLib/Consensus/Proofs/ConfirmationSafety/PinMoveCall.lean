module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveBranch
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveWeights

/-!
# What both branches of a call can move

`call_moves` adds up the weighted rises and falls of every validator on both branches.

The sum is within `pinMoveCharge`, the due correlation penalties and the slack for new slashings.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network
open Models.Network.PinJointRun (MoveWeights)

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The arithmetic of one validator and of the sum -/

/-- One validator's weighted moves, split into the terms of the charge. -/
private theorem key_le {RA FA RB FB rA fA rB fB X Y S D sA sB uA uB dA dB nA nB ra a b w : ℕ}
    (hRA : RA ≤ ra) (hRB : RB ≤ 3) (hR : RA + RB ≤ 3) (hFA : FA ≤ a) (hFB : FB ≤ b)
    (hF : FA + FB ≤ w) (nine : FA + FB ≤ 9)
    (riseA : RA * rA ≤ RA * (X + uA + S + sA)) (fallA : FA * fA ≤ FA * (Y + dA + D + nA))
    (riseB : RB * rB ≤ RB * (X + uB + S + sB)) (fallB : FB * fB ≤ FB * (Y + dB + D + nB)) :
    RA * rA + FA * fA + (RB * rB + FB * fB) ≤
      3 * X + w * Y + 3 * S + 9 * D + (ra * uA + 3 * uB) + (ra * sA + 3 * sB) +
        (a * dA + b * dB) + (FA * nA + FB * nB) := by
  have x := Nat.mul_le_mul_right X hR
  have s := Nat.mul_le_mul_right S hR
  have y := Nat.mul_le_mul_right Y hF
  have d := Nat.mul_le_mul_right D nine
  have ua := Nat.mul_le_mul_right uA hRA
  have ub := Nat.mul_le_mul_right uB hRB
  have sa := Nat.mul_le_mul_right sA hRA
  have sb := Nat.mul_le_mul_right sB hRB
  have da := Nat.mul_le_mul_right dA hFA
  have db := Nat.mul_le_mul_right dB hFB
  linarith

/-- **The weighted moves of all validators, as sums of the terms of the charge.**

`P` and `Q` tell which validators each branch weighs, and `C` holds the members of `fin`. -/
private theorem sum_le {ι : Type} [DecidableEq ι] {U C : Finset ι} {P Q : ι → Prop}
    [DecidablePred P] [DecidablePred Q]
    {RA FA RB FB rA fA rB fB X Y S D sA sB uA uB dA dB nA nB : ι → ℕ} {ra a b w : ℕ}
    (weights : ∀ v ∈ U, RA v ≤ ra ∧ RB v ≤ 3 ∧ RA v + RB v ≤ 3 ∧ FA v ≤ a ∧ FB v ≤ b ∧
      FA v + FB v ≤ w ∧ FA v + FB v ≤ 9)
    (outA : ∀ v, ¬ P v → RA v = 0 ∧ FA v = 0) (outB : ∀ v, ¬ Q v → RB v = 0 ∧ FB v = 0)
    (movesA : ∀ v ∈ U.filter P, (RA v ≠ 0 → rA v ≤ (if v ∈ C then X v else uA v) + S v + sA v) ∧
      fA v ≤ (if v ∈ C then Y v else dA v) + D v + nA v)
    (movesB : ∀ v ∈ U.filter Q, rB v ≤ (if v ∈ C then X v else uB v) + S v + sB v ∧
      fB v ≤ (if v ∈ C then Y v else dB v) + D v + nB v) :
    ∑ v ∈ U, (RA v * rA v + FA v * fA v + (RB v * rB v + FB v * fB v)) ≤
      3 * ∑ v ∈ C, X v + w * ∑ v ∈ C, Y v + 3 * ∑ v ∈ U, S v + 9 * ∑ v ∈ U, D v +
        (ra * ∑ v ∈ (U.filter P).filter (· ∉ C), uA v +
          3 * ∑ v ∈ (U.filter Q).filter (· ∉ C), uB v) +
        (ra * ∑ v ∈ U.filter P, sA v + 3 * ∑ v ∈ U.filter Q, sB v) +
        (a * ∑ v ∈ (U.filter P).filter (· ∉ C), dA v +
          b * ∑ v ∈ (U.filter Q).filter (· ∉ C), dB v) +
        ∑ v ∈ U, (FA v * nA v + FB v * nB v) := by
  have inC : ∀ f : ι → ℕ, ∑ v ∈ U, (if v ∈ C then f v else 0) ≤ ∑ v ∈ C, f v := fun f => by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset fun v m => (Finset.mem_filter.mp m).2
  have x := Nat.mul_le_mul_left 3 (inC X)
  have y := Nat.mul_le_mul_left w (inC Y)
  have each : ∀ v ∈ U, RA v * rA v + FA v * fA v + (RB v * rB v + FB v * fB v) ≤
      3 * (if v ∈ C then X v else 0) + w * (if v ∈ C then Y v else 0) + 3 * S v + 9 * D v +
        (ra * (if P v ∧ v ∉ C then uA v else 0) + 3 * (if Q v ∧ v ∉ C then uB v else 0)) +
        (ra * (if P v then sA v else 0) + 3 * (if Q v then sB v else 0)) +
        (a * (if P v ∧ v ∉ C then dA v else 0) + b * (if Q v ∧ v ∉ C then dB v else 0)) +
        (FA v * nA v + FB v * nB v) := by
    intro v inU
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := weights v inU
    refine key_le h1 h2 h3 h4 h5 h6 h7 ?_ ?_ ?_ ?_
    · by_cases p : P v
      · by_cases z : RA v = 0
        · simp [z]
        · refine Nat.mul_le_mul_left _
            (((movesA v (Finset.mem_filter.mpr ⟨inU, p⟩)).1 z).trans ?_)
          by_cases c : v ∈ C <;> simp [p, c]
      · simp [(outA v p).1]
    · by_cases p : P v
      · refine Nat.mul_le_mul_left _ ((movesA v (Finset.mem_filter.mpr ⟨inU, p⟩)).2.trans ?_)
        by_cases c : v ∈ C <;> simp [p, c]
      · simp [(outA v p).2]
    · by_cases q : Q v
      · refine Nat.mul_le_mul_left _ ((movesB v (Finset.mem_filter.mpr ⟨inU, q⟩)).1.trans ?_)
        by_cases c : v ∈ C <;> simp [q, c]
      · simp [(outB v q).1]
    · by_cases q : Q v
      · refine Nat.mul_le_mul_left _ ((movesB v (Finset.mem_filter.mpr ⟨inU, q⟩)).2.trans ?_)
        by_cases c : v ∈ C <;> simp [q, c]
      · simp [(outB v q).2]
  refine (Finset.sum_le_sum each).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.filter_filter, Finset.sum_filter]
    at x y ⊢
  omega

/-- A constant on the members of a set sums to at most its size times that constant. -/
private theorem sum_ite_le {ι : Type} [DecidableEq ι] (U S : Finset ι) (c : ℕ) :
    ∑ v ∈ U, (if v ∈ S then c else 0) ≤ S.card * c := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Finset.card_le_card fun v m => (Finset.mem_filter.mp m).2)

/-! ## The validators with a weight -/

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- A member of a core of an epoch up to three after `fin` is in the registry of `fin`. -/
theorem inside_of_core (setup : Setup history state) {y : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, fin⟩ ⟨.pq, y⟩) {t : Epoch} {v : ValidatorIndex}
    (member : v ∈ coreSetAt y (Nat.le_refl _) t)
    (early : t.toNat ≤ (getCurrentEpoch fin).toNat + 3) :
    v.toNat < fin.validators.data.size := by
  have seed := setup.seed
  have small := UInt64.toNat_lt t
  have active := PinBranchDrift.active_of_coreSetAt (Nat.le_refl _) (setup.wellFormed run) member
  have kept := activeKept_of_chainSteps_of_pq run.chainSteps (show Fork.izar ≤ Fork.pq by decide)
    t (by rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]; dsimp only; omega) v.toNat
  dsimp only at kept
  rw [kept] at active
  obtain ⟨o, found, -⟩ := isActiveAt_eq_true_iff.mp active
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- The cores that the counted branch weighs: the split's next one and the counted state's two. -/
def countedCores (split counted : BeaconState preset .pq) : Finset ValidatorIndex :=
  coreSetAt split (Nat.le_refl _) (getCurrentEpoch split + 1) ∪
    (coreSetAt counted (Nat.le_refl _) (getPreviousEpoch counted) ∪
      coreSetAt counted (Nat.le_refl _) (getCurrentEpoch counted))

private theorem next_toNat (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (s : BeaconState preset .pq) :
    (getCurrentEpoch s + 1).toNat = (getCurrentEpoch s).toNat + 1 := by
  have top := getCurrentEpoch_succ_lt_farFuture twoSlots s
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

/-- A core within two epochs stays along a run. -/
private theorem core_kept (window : RingWindow preset) {x y : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, x⟩ ⟨.pq, y⟩) {t : Epoch}
    (above : t.toNat ≤ (getCurrentEpoch x).toNat + 1)
    (below : (getCurrentEpoch y).toNat ≤ t.toNat + 1) :
    coreSetAt y (Nat.le_refl _) t = coreSetAt x (Nat.le_refl _) t :=
  coreSetAt_kept window (Nat.le_refl _) run (hi := (getCurrentEpoch y).toNat)
    (fun E low high => by omega) (Nat.le_refl _)

/-- A state holds the cores of its previous, current and next epoch. -/
private theorem held_of_core (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {y : BeaconState preset .pq} {t : Epoch} {v : ValidatorIndex}
    (member : v ∈ coreSetAt y (Nat.le_refl _) t) (low : (getCurrentEpoch y).toNat ≤ t.toNat + 1)
    (high : t.toNat ≤ (getCurrentEpoch y).toNat + 1) (positive : 0 < (getCurrentEpoch y).toNat) :
    v ∈ heldCoreSets y (Nat.le_refl _) := by
  have next := next_toNat twoSlots y
  have previous := getPreviousEpoch_toNat y
  simp only [heldCoreSets, Finset.mem_union]
  have cases : t.toNat = (getPreviousEpoch y).toNat ∨ t.toNat = (getCurrentEpoch y).toNat ∨
      t.toNat = (getCurrentEpoch y + 1).toNat := by omega
  rcases cases with same | same | same
  · exact .inl (.inl (by rwa [← UInt64.toNat_inj.mp same]))
  · exact .inl (.inr (by rwa [← UInt64.toNat_inj.mp same]))
  · exact .inr (by rwa [← UInt64.toNat_inj.mp same])

/-- A held core is of the previous, the current or the next epoch. -/
private theorem epoch_of_held (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {y : BeaconState preset .pq} {v : ValidatorIndex}
    (held : v ∈ heldCoreSets y (Nat.le_refl _)) :
    ∃ t : Epoch, v ∈ coreSetAt y (Nat.le_refl _) t ∧
      (getCurrentEpoch y).toNat ≤ t.toNat + 1 ∧ t.toNat ≤ (getCurrentEpoch y).toNat + 1 := by
  have next := next_toNat twoSlots y
  have previous := getPreviousEpoch_toNat y
  simp only [heldCoreSets, Finset.mem_union] at held
  rcases held with (before | now) | after
  · exact ⟨_, before, by omega, by omega⟩
  · exact ⟨_, now, by omega, by omega⟩
  · exact ⟨_, after, by omega, by omega⟩

/-- A state in the epoch before the counted one already holds the cores of the counted branch. -/
theorem counted_held (setup : Setup history state)
    -- The call is at most two epochs after `fin`.
    (three : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch fin).toNat + 2)
    {split counted m : BeaconState preset .pq}
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (first : Run config checks ⟨.pq, split⟩ ⟨.pq, m⟩)
    (second : Run config checks ⟨.pq, m⟩ ⟨.pq, counted⟩)
    (before : (getCurrentEpoch m).toNat + 1 = (getCurrentEpoch counted).toNat) :
    countedCores split counted ⊆ heldCoreSets m (Nat.le_refl _) := by
  intro v member
  have positive := setup.positive
  have shallow := setup.shallow
  have splitM := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps first.chainSteps)
  dsimp only at splitM
  have next := next_toNat setup.twoSlots split
  have previous := getPreviousEpoch_toNat counted
  simp only [countedCores, Finset.mem_union] at member
  rcases member with atSplit | old | now
  · rw [← core_kept setup.window first (by omega) (by omega)] at atSplit
    exact held_of_core setup.twoSlots atSplit (by omega) (by omega) (by omega)
  · rw [core_kept setup.window second (by omega) (by omega)] at old
    exact held_of_core setup.twoSlots old (by omega) (by omega) (by omega)
  · rw [core_kept setup.window second (by omega) (by omega)] at now
    exact held_of_core setup.twoSlots now (by omega) (by omega) (by omega)

/-- **A slashing penalty on the counted branch is either shown by the call or new after the split.**
-/
theorem shown_or_new (setup : Setup history state) {split counted : BeaconState preset .pq}
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, state⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    {v : ValidatorIndex} (member : v ∈ countedCores split counted)
    (flag : (slashedFlagAt counted v.toNat).getD false = true) :
    (v ∈ heldCoreSets fin (Nat.le_refl _) ∪ heldCoreSets state (Nat.le_refl _) ∧
        (slashedFlagAt state v.toNat).getD false = true) ∨
      v ∈ pinNewlySlashed (Nat.le_refl _) split counted := by
  have positive := setup.positive
  have shallow := setup.shallow
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitCall := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps runA.chainSteps)
  have splitLast := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps runB.chainSteps)
  dsimp only at finSplit splitCall splitLast
  have next := next_toNat setup.twoSlots split
  have support : v ∈ heldCoreSets split (Nat.le_refl _) ∪ heldCoreSets counted (Nat.le_refl _) := by
    have previous := getPreviousEpoch_toNat counted
    simp only [countedCores, Finset.mem_union] at member
    rcases member with atSplit | old | now
    · exact Finset.mem_union_left _
        (held_of_core setup.twoSlots atSplit (by omega) (by omega) (by omega))
    · exact Finset.mem_union_right _
        (held_of_core setup.twoSlots old (by omega) (by omega) (by omega))
    · exact Finset.mem_union_right _
        (held_of_core setup.twoSlots now (by omega) (by omega) (by omega))
  cases atSplit : (slashedFlagAt split v.toNat).getD false with
  | false => exact .inr (Finset.mem_filter.mpr ⟨support, atSplit, flag⟩)
  | true =>
    refine .inl ⟨?_, flag_kept runA atSplit⟩
    -- A slashed validator can't enter a core, so the split already held it.
    have held : v ∈ heldCoreSets split (Nat.le_refl _) := by
      rcases Finset.mem_union.mp support with here | there
      · exact here
      · cases found : split.validators.data[v.toNat]? with
        | none => simp [slashedFlagAt, found] at atSplit
        | some o =>
          exact PinSlashCharge.heldCoreSets_of_slashed (Nat.le_refl _) setup.genesis setup.caps
            setup.order setup.window (history.append fromFin) runB (by omega) found
            (by simpa [slashedFlagAt, found] using atSplit) there
    obtain ⟨t, inCore, low, high⟩ := epoch_of_held setup.twoSlots held
    by_cases old : t.toNat ≤ (getCurrentEpoch fin).toNat + 1
    · rw [core_kept setup.window fromFin (by omega) (by omega)] at inCore
      exact Finset.mem_union_left _
        (held_of_core setup.twoSlots inCore (by omega) (by omega) (by omega))
    · rw [← core_kept setup.window runA (by omega) (by omega)] at inCore
      exact Finset.mem_union_right _
        (held_of_core setup.twoSlots inCore (by omega) (by omega) (by omega))

/-! ## The ceiling -/

/-- Along a run after `fin` a validator moves at most its stored maximum at each epoch end. -/
theorem keyEnd_le_cap (setup : Setup history state) {x y : ForkedBeaconState preset}
    (pre : Run config checks ⟨.pq, fin⟩ x) (run : Run config checks x y) {i : ℕ}
    (inside : i < fin.validators.data.size) :
    run.keyEndRise i ≤ ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        capAt ⟨.pq, fin⟩ i ∧
      run.keyEndFall i ≤ ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        capAt ⟨.pq, fin⟩ i := by
  induction run with
  | nil => simp [Run.keyEndRise, Run.keyEndFall]
  | @snoc m z head step ih =>
    obtain ⟨rises, falls⟩ := ih
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have atM := setup.effective_le_cap (pre.append head) inside
    have atZ := setup.effective_le_cap (pre.append (head.snoc step)) inside
    have one : step.keyEndRise i ≤ ((getCurrentEpoch z.state).toNat -
          (getCurrentEpoch m.state).toNat) * capAt ⟨.pq, fin⟩ i ∧
        step.keyEndFall i ≤ ((getCurrentEpoch z.state).toNat -
          (getCurrentEpoch m.state).toNat) * capAt ⟨.pq, fin⟩ i := by
      cases step with
      | block => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | slot ok =>
        simp only [Step.keyEndRise, Step.keyEndFall]
        split
        · rename_i lt
          have more := Nat.mul_le_mul_right (capAt ⟨.pq, fin⟩ i)
            (show 1 ≤ (getCurrentEpoch z.state).toNat - (getCurrentEpoch m.state).toNat from by
              have := UInt64.lt_iff_toNat_lt.mp lt
              omega)
          omega
        · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    have ends : (getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat =
        ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) +
          ((getCurrentEpoch z.state).toNat - (getCurrentEpoch m.state).toNat) := by omega
    simp only [Run.keyEndRise, Run.keyEndFall]
    rw [ends, Nat.add_mul]
    omega

/-- One validator's weighted moves are at most 36 times its stored maximum. -/
private theorem key_ceiling {RA FA RB FB rA fA rB fB cap nA nB : ℕ} (hR : RA + RB ≤ 3)
    (hF : FA + FB ≤ 9) (hA : nA ≤ 3) (hB : nB ≤ 3) (riseA : rA ≤ nA * cap) (fallA : fA ≤ nA * cap)
    (riseB : rB ≤ nB * cap) (fallB : fB ≤ nB * cap) :
    RA * rA + FA * fA + (RB * rB + FB * fB) ≤ 36 * cap := by
  have a := Nat.mul_le_mul_right cap hA
  have b := Nat.mul_le_mul_right cap hB
  have r1 := Nat.mul_le_mul_left RA (riseA.trans a)
  have r2 := Nat.mul_le_mul_left RB (riseB.trans b)
  have f1 := Nat.mul_le_mul_left FA (fallA.trans a)
  have f2 := Nat.mul_le_mul_left FB (fallB.trans b)
  have r := Nat.mul_le_mul_right (3 * cap) hR
  have f := Nat.mul_le_mul_right (3 * cap) hF
  linarith

/-! ## Both branches -/

/-- The weights of the charge at each depth cover those of the keys. -/
private theorem weights_le {n d : ℕ} (deep : n + 2 ≤ d) (shallow : d ≤ 4) :
    ∃ ra a b : ℕ, (∀ RA FA RB FB : ℕ, PinJointRun.MoveWeights n RA FA RB FB →
        (if n = 0 then 0 else RA) ≤ ra ∧ RB ≤ 3 ∧ (if n = 0 then 0 else RA) + RB ≤ 3 ∧
          FA ≤ a ∧ FB ≤ b ∧ FA + FB ≤ (pinMoveWeights d).1 ∧ FA + FB ≤ 9 ∧ FB ≤ 5) ∧
      ra + 3 ≤ (pinMoveWeights d).2.1 ∧ a + b ≤ (pinMoveWeights d).2.2 := by
  unfold MoveWeights pinMoveWeights
  have cases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases cases with rfl | rfl | rfl
  · refine ⟨0, 0, 2, fun RA FA RB FB h => ?_, by simp, by simp⟩
    obtain rfl : n = 0 := by omega
    simp at h ⊢
    omega
  · refine ⟨2, 4, 3, fun RA FA RB FB h => ?_, by simp, by simp⟩
    simp only [show ¬ 3 ≤ 2 by decide, ↓reduceIte]
    split <;> omega
  · refine ⟨2, 5, 5, fun RA FA RB FB h => ?_, by simp, by simp⟩
    simp only [show ¬ 4 ≤ 2 by decide, show ¬ 4 = 3 by decide, ↓reduceIte]
    split <;> omega

/-- **The weighted moves of both branches are within the charge of the call.**

The call's branch runs to `state`, and the counted branch to `counted`.

A validator has a weight on a branch only if that branch weighs a core with it.

The charge reads only `fin` and `state`.

The correlation penalties and the slashings after the split have their own terms. -/
theorem call_moves (setup : Setup history state)
    -- The call is at most two epochs after `fin`, so the window has at most three ends.
    (three : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch fin).toNat + 2)
    {split counted : BeaconState preset .pq}
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, state⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (later : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (U : Finset ValidatorIndex) (RA FA RB FB : ValidatorIndex → ℕ)
    (weights : ∀ v, MoveWeights ((getCurrentEpoch state).toNat - (getCurrentEpoch split).toNat)
      (RA v) (FA v) (RB v) (FB v))
    (outA : ∀ v, v ∉ heldCoreSets state (Nat.le_refl _) → RA v = 0 ∧ FA v = 0)
    (outB : ∀ v, v ∉ countedCores split counted → RB v = 0 ∧ FB v = 0) :
    ∑ v ∈ U, (RA v * runA.keyEndRise v.toNat + FA v * runA.keyEndFall v.toNat +
        (RB v * runB.keyEndRise v.toNat + FB v * runB.keyEndFall v.toNat)) ≤
      pinMoveCharge config state fin + 9 * pinCorrelation state fin +
        38 * pinSlashSlack (Nat.le_refl _) split state counted := by
  classical
  have positive := setup.positive
  have shallow := setup.shallow
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitCall := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps runA.chainSteps)
  dsimp only at finSplit splitCall
  set n := (getCurrentEpoch state).toNat - (getCurrentEpoch split).toNat with nEq
  -- Each validator with a weight is in the registry of `fin`.
  have insideA : ∀ v ∈ heldCoreSets state (Nat.le_refl _), v.toNat < fin.validators.data.size :=
    fun v held => by
      obtain ⟨t, inCore, -, high⟩ := epoch_of_held setup.twoSlots held
      exact inside_of_core setup (fromFin.append runA) inCore (by omega)
  have insideB : ∀ v ∈ countedCores split counted, v.toNat < fin.validators.data.size :=
    fun v member => by
      have next := next_toNat setup.twoSlots split
      have previous := getPreviousEpoch_toNat counted
      simp only [countedCores, Finset.mem_union] at member
      rcases member with atSplit | old | now
      · exact inside_of_core setup fromFin atSplit (by omega)
      · exact inside_of_core setup (fromFin.append runB) old (by omega)
      · exact inside_of_core setup (fromFin.append runB) now (by omega)
  unfold pinMoveCharge
  rw [dite_eq_left (show Fork.pq ≤ Fork.pq from Nat.le_refl _)]
  split
  · -- Without the estimates, each epoch end moves at most the stored maximum.
    rw [Nat.add_assoc]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    have each : ∀ v ∈ U, RA v * runA.keyEndRise v.toNat + FA v * runA.keyEndFall v.toNat +
        (RB v * runB.keyEndRise v.toNat + FB v * runB.keyEndFall v.toNat) ≤
          if v.toNat < fin.validators.data.size then 36 * capAt ⟨.pq, fin⟩ v.toNat else 0 := by
      intro v _
      split
      · rename_i inside
        obtain ⟨riseA, fallA⟩ := keyEnd_le_cap setup fromFin runA inside
        obtain ⟨riseB, fallB⟩ := keyEnd_le_cap setup fromFin runB inside
        have bound := weights v
        unfold MoveWeights at bound
        exact key_ceiling (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega)
          riseA fallA riseB fallB
      · rename_i outside
        obtain ⟨a, b⟩ := outA v fun held => outside (insideA v held)
        obtain ⟨c, d⟩ := outB v fun held => outside (insideB v held)
        simp [a, b, c, d]
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.sum_filter, sum_toNat_image _ fun i => 36 * capAt ⟨.pq, fin⟩ i]
    unfold pinMoveCeiling
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset fun i member => ?_
    obtain ⟨v, inside, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_range.mpr (Finset.mem_filter.mp inside).2
  rename_i gate
  rw [not_or, not_or, Nat.not_lt, Nat.not_lt, Nat.not_lt] at gate
  have estimated : Estimated config state fin := ⟨gate.1, gate.2.1, gate.2.2⟩
  obtain ⟨ra, a, b, bounds, sharedLe, fallLe⟩ := weights_le (n := n) (d := pinDepth state fin)
    (by unfold pinDepth; omega) (by unfold pinDepth; omega)
  have limited := limitsWithin_pinCoreChurn setup
  have whole := Finset.Subset.refl (heldCoreSets fin (Nat.le_refl _))
  -- The branches, one by one.
  obtain ⟨upA, downA, shA, movesA, shASum, upASum, downASum⟩ :=
    branch_moves setup estimated limited whole whole fromFin runA (call := counted) later near
      (U.filter (· ∈ heldCoreSets state (Nat.le_refl _)))
      (.inl ⟨Nat.le_refl _, fun v member => (Finset.mem_filter.mp member).2, fun _ _ old => old⟩)
      fun _ _ _ => Apart.of_short (by dsimp only; omega)
  obtain ⟨upB, downB, shB, movesB, shBSum, upBSum, downBSum⟩ :=
    branch_moves setup estimated limited whole whole fromFin runB (call := counted)
      (Nat.le_refl _) near (U.filter (· ∈ countedCores split counted))
      (.inr fun m first second _ before => ⟨fun v member =>
        counted_held setup three finSplit near first second before (Finset.mem_filter.mp member).2,
          fun _ _ old => .inl old⟩)
      fun _ _ _ => Apart.of_short (by dsimp only; omega)
  -- Without an epoch end the call's branch has no rise, so its rise weight counts as zero.
  have flat : n = 0 → ∀ i, runA.keyEndRise i = 0 := fun zero i =>
    (keyEnd_zero runA (by dsimp only; omega) i).1
  have total := sum_le (U := U) (C := heldCoreSets fin (Nat.le_refl _))
    (P := (· ∈ heldCoreSets state (Nat.le_refl _))) (Q := (· ∈ countedCores split counted))
    (RA := fun v => if n = 0 then 0 else RA v) (FA := FA) (RB := RB) (FB := FB)
    (rA := fun v => runA.keyEndRise v.toNat) (fA := fun v => runA.keyEndFall v.toNat)
    (rB := fun v => runB.keyEndRise v.toNat) (fB := fun v => runB.keyEndFall v.toNat)
    (X := fun v => pinMemberRise config (Nat.le_refl _) state fin (pinDepth state fin - 1) v.toNat)
    (Y := fun v => pinMemberFall config (Nat.le_refl _) state fin (pinDepth state fin - 1) v.toNat)
    (S := fun v => pinInflowShare counted fin v.toNat) (D := duePenalty state fin)
    (sA := shA) (sB := shB) (uA := upA) (uB := upB) (dA := downA) (dB := downB)
    (nA := newPenalty fin state) (nB := newPenalty fin counted) (ra := ra) (a := a) (b := b)
    (w := (pinMoveWeights (pinDepth state fin)).1)
    (fun v _ => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := bounds _ _ _ _ (weights v)
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩)
    (fun v out => by simp [outA v out])
    outB (fun v member => ⟨fun _ => (movesA v member).1, (movesA v member).2⟩) movesB
  have same : ∑ v ∈ U, (RA v * runA.keyEndRise v.toNat + FA v * runA.keyEndFall v.toNat +
      (RB v * runB.keyEndRise v.toNat + FB v * runB.keyEndFall v.toNat)) =
      ∑ v ∈ U, ((if n = 0 then 0 else RA v) * runA.keyEndRise v.toNat +
        FA v * runA.keyEndFall v.toNat +
          (RB v * runB.keyEndRise v.toNat + FB v * runB.keyEndFall v.toNat)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases zero : n = 0
    · simp [flat zero, zero]
    · simp [zero]
  rw [same]
  refine total.trans ?_
  -- The landings go to different validators.
  have shares : ∑ v ∈ U, pinInflowShare counted fin v.toNat ≤ pinLandingMass state fin := by
    rw [sum_toNat_image _ (pinInflowShare counted fin)]
    exact shares_le near _
  have due : ∑ v ∈ U, duePenalty state fin v ≤ pinCorrelation state fin := by
    unfold duePenalty pinCorrelation
    rw [dite_eq_left (show Fork.pq ≤ Fork.pq from Nat.le_refl _)]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset fun v member => ?_
    obtain ⟨held, isDue⟩ := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨held, isDue⟩
  -- The new penalties are shown by the call, or in the slack.
  set shown := (heldCoreSets fin (Nat.le_refl _) ∪ heldCoreSets state (Nat.le_refl _)).filter
    fun v => (state.validators.data[v.toNat]?).any (·.slashed) with shownEq
  have flagged : ∀ v : ValidatorIndex, (slashedFlagAt state v.toNat).getD false = true →
      (state.validators.data[v.toNat]?).any (·.slashed) = true := fun v flag => by
    cases found : state.validators.data[v.toNat]? <;> simp_all [slashedFlagAt]
  have penalties : ∑ v ∈ U, (FA v * newPenalty fin state v + FB v * newPenalty fin counted v) ≤
      (pinMoveWeights (pinDepth state fin)).1 * (shown.card * slashUnit preset) +
        5 * ((pinNewlySlashed (Nat.le_refl _) split counted).card * slashUnit preset) := by
    have each : ∀ v ∈ U, FA v * newPenalty fin state v + FB v * newPenalty fin counted v ≤
        (if v ∈ shown then (pinMoveWeights (pinDepth state fin)).1 * slashUnit preset else 0) +
          if v ∈ pinNewlySlashed (Nat.le_refl _) split counted then 5 * slashUnit preset
          else 0 := by
      intro v _
      obtain ⟨-, -, -, -, -, both, -, five⟩ := bounds _ _ _ _ (weights v)
      have joint := Nat.mul_le_mul_right (slashUnit preset) both
      rw [Nat.add_mul] at joint
      have small := Nat.mul_le_mul_right (slashUnit preset) five
      have partA : FA v * newPenalty fin state v ≤ if v ∈ shown then FA v * slashUnit preset
          else 0 := by
        by_cases held : v ∈ heldCoreSets state (Nat.le_refl _)
        · unfold newPenalty
          split
          · rename_i new
            rw [ite_eq_left (Finset.mem_filter.mpr
              ⟨Finset.mem_union_right _ held, flagged v new.2⟩)]
          · simp
        · simp [(outA v held).2]
      have partB : FB v * newPenalty fin counted v ≤
          if v ∈ shown ∨ v ∈ pinNewlySlashed (Nat.le_refl _) split counted then
            FB v * slashUnit preset else 0 := by
        by_cases held : v ∈ countedCores split counted
        · unfold newPenalty
          split
          · rename_i new
            rw [ite_eq_left ((shown_or_new setup fromFin runA runB held new.2).imp_left
              fun ⟨core, flag⟩ => Finset.mem_filter.mpr ⟨core, flagged v flag⟩)]
          · simp
        · simp [(outB v held).2]
      by_cases s : v ∈ shown <;>
        by_cases w : v ∈ pinNewlySlashed (Nat.le_refl _) split counted <;>
          simp only [s, w, ↓reduceIte, or_true, or_false] at partA partB ⊢ <;> omega
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add ?_ ?_
    · refine (sum_ite_le U shown _).trans (le_of_eq ?_)
      ring
    · refine (sum_ite_le U _ _).trans (le_of_eq ?_)
      ring
  have slack : 5 * ((pinNewlySlashed (Nat.le_refl _) split counted).card * slashUnit preset) ≤
      38 * pinSlashSlack (Nat.le_refl _) split state counted := by
    have unit : slashUnit preset ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
        (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat +
          2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      have narrow := estimated.narrow
      unfold slashUnit
      omega
    unfold pinSlashSlack
    have some := Nat.mul_le_mul_left
      (pinNewlySlashed (Nat.le_refl _) split counted).card unit
    rw [Nat.add_mul]
    omega
  have shownIs : pinShownSlashings (Nat.le_refl _) state fin = shown.card * slashUnit preset := rfl
  rw [← shownIs] at penalties
  -- Add the parts.
  have t1 := Nat.mul_le_mul_left 3 shares
  have t2 := Nat.mul_le_mul_left 9 due
  have t3 := Nat.mul_le_mul_left ra upASum
  have t4 := Nat.mul_le_mul_left 3 upBSum
  have t5 := Nat.mul_le_mul_left ra shASum
  have t6 := Nat.mul_le_mul_left 3 shBSum
  have t7 := Nat.mul_le_mul_left a downASum
  have t8 := Nat.mul_le_mul_left b downBSum
  have r1 := Nat.mul_le_mul_right
    (pinSharedRise config (Nat.le_refl _) state fin (pinDepth state fin - 1) +
      (pinEntrantMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1)).1) sharedLe
  have r2 := Nat.mul_le_mul_right
    (pinEntrantMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1)).2 fallLe
  linarith

end EthLib.Consensus.PinMove
