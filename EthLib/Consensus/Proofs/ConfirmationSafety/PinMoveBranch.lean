module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveEntrants
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyPath
import EthLib.Consensus.Proofs.AccountableSafetyPq.CapRise
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinSlashCharge
import EthLib.Consensus.Proofs.Transition.RootLinks

/-!
# What the validators of one branch can move

A branch runs from `fin` through the split to its last state.

`branch_moves` bounds the rises and falls of the validators in the cores that a branch weighs.

It covers the epoch ends after the split.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The last epoch end of a run -/

/-- A run without an epoch end moves no effective balance. -/
theorem keyEnd_zero {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (same : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat) (i : ℕ) :
    run.keyEndRise i = 0 ∧ run.keyEndFall i = 0 := by
  induction run with
  | nil => simp [Run.keyEndRise, Run.keyEndFall]
  | @snoc m z pre step ih =>
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    obtain ⟨rises, falls⟩ := ih (by omega)
    simp only [Run.keyEndRise, Run.keyEndFall, rises, falls, Nat.zero_add]
    cases step with
    | block => exact ⟨rfl, rfl⟩
    | slot ok =>
      have stays : ¬ getCurrentEpoch m.state < getCurrentEpoch z.state := fun lt => by
        have := UInt64.lt_iff_toNat_lt.mp lt
        omega
      simp [Step.keyEndRise, Step.keyEndFall, stays]

/-- A run that crosses an epoch end has a last one. -/
theorem last_end {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (cross : (getCurrentEpoch x.state).toNat < (getCurrentEpoch y.state).toNat) :
    ∃ (m z : ForkedBeaconState preset) (pre : Run config checks x m)
      (ok : advanceSlotAcross config checks m = .ok z) (tail : Run config checks z y),
      run = (pre.snoc (.slot ok)).append tail ∧
      (getCurrentEpoch m.state).toNat + 1 = (getCurrentEpoch z.state).toNat ∧
      (getCurrentEpoch z.state).toNat = (getCurrentEpoch y.state).toNat := by
  induction run with
  | nil => exact absurd cross (Nat.lt_irrefl _)
  | @snoc m z pre step ih =>
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    by_cases here : (getCurrentEpoch m.state).toNat = (getCurrentEpoch z.state).toNat
    · obtain ⟨a, b, head, ok, tail, joined, next, same⟩ := ih (by omega)
      exact ⟨a, b, head, ok, tail.snoc step, by rw [joined]; rfl, next, same.trans here⟩
    · cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        refine absurd (congrArg UInt64.toNat ?_) here
        have slot := (frame_processBlock blockRun.processedOk).slot
        simp only [getCurrentEpoch, ApplySignedBlockRun.result, slot]
      | slot ok =>
        refine ⟨m, z, pre, ok, .nil, rfl, ?_, rfl⟩
        have moved := (advanceSlotAcross_cases ok).1
        have after := getCurrentEpoch_toNat z.state
        rw [moved, Nat.succ_div] at after
        have before := getCurrentEpoch_toNat m.state
        split at after <;> omega

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-! ## The cores of the window -/

/-- Two states of one epoch hold the same cores. -/
theorem held_same_epoch (window : RingWindow preset) {a b : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, a⟩ ⟨.pq, b⟩)
    (same : (getCurrentEpoch b).toNat = (getCurrentEpoch a).toNat) :
    heldCoreSets b (Nat.le_refl _) = heldCoreSets a (Nat.le_refl _) := by
  have epoch : getCurrentEpoch b = getCurrentEpoch a := UInt64.toNat_inj.mp same
  have previous : getPreviousEpoch b = getPreviousEpoch a := by
    simp only [getPreviousEpoch, epoch]
  have kept : ∀ t, coreSetAt b (Nat.le_refl _) t = coreSetAt a (Nat.le_refl _) t := fun t =>
    coreSetAt_kept window (Nat.le_refl _) run (hi := (getCurrentEpoch a).toNat)
      (fun E low high => by omega) (by omega)
  simp only [heldCoreSets, previous, epoch, kept]

/-- A smaller last epoch asks less. -/
theorem Present.mono {x : ForkedBeaconState preset} {i last sooner : ℕ}
    (present : Present config x i last) (le : sooner ≤ last) : Present config x i sooner := by
  obtain ⟨t, fixed, active, late⟩ := present
  exact ⟨t, fixed, active, by omega⟩

/-- A member of a core that `fin` holds can't withdraw in the window. -/
theorem core_present (setup : Setup history state) (estimated : Estimated config state fin)
    {v : ValidatorIndex} (held : v ∈ heldCoreSets fin (Nat.le_refl _)) :
    v.toNat < fin.validators.data.size ∧
      Present config ⟨.pq, fin⟩ v.toNat ((getCurrentEpoch state).toNat + 1) := by
  have deep := estimated.deep
  have call := setup.call
  have seed := setup.seed
  have top := getCurrentEpoch_succ_lt_farFuture setup.twoSlots fin
  have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have previous := getPreviousEpoch_toNat fin
  unfold pinDepth at deep
  obtain ⟨t, inCore, low, high⟩ : ∃ t : Epoch, v ∈ coreSetAt fin (Nat.le_refl _) t ∧
      (getCurrentEpoch fin).toNat ≤ t.toNat + 1 ∧ t.toNat ≤ (getCurrentEpoch fin).toNat + 1 := by
    simp only [heldCoreSets, Finset.mem_union] at held
    rcases held with (before | now) | next
    · exact ⟨_, before, by omega, by omega⟩
    · exact ⟨_, now, by omega, by omega⟩
    · refine ⟨_, next, ?_⟩
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega
  have active := PinBranchDrift.active_of_coreSetAt (Nat.le_refl _) (setup.wellFormed .nil) inCore
  obtain ⟨o, found, -⟩ := isActiveAt_eq_true_iff.mp active
  refine ⟨(Array.getElem?_eq_some_iff.mp found).1, t, ?_, active, by omega⟩
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  dsimp only
  omega

/-! ## The slashing penalties -/

/-- What one new slashing can take: its initial penalty, one increment and one downward band. -/
def slashUnit (preset : Preset) : ℕ :=
  preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
      (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand

/-- The term of validator `v` in `pinCorrelation`. -/
def duePenalty (state fin : BeaconState preset .pq) (v : ValidatorIndex) : ℕ :=
  if v ∈ heldCoreSets fin (Nat.le_refl _) ∧ pinCorrelationDue state fin v = true then
    capAt ⟨.pq, fin⟩ v.toNat else 0

/-- What validator `v` pays if it is slashed between `fin` and `last`. -/
def newPenalty (fin last : BeaconState preset .pq) (v : ValidatorIndex) : ℕ :=
  if (slashedFlagAt fin v.toNat).getD false = false ∧
      (slashedFlagAt last v.toNat).getD false = true then slashUnit preset else 0

/-- **The slashing debits and fines of a validator are within these two penalties.** -/
theorem debit_le (setup : Setup history state) {y last : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, fin⟩ ⟨.pq, y⟩) (tail : Run config checks ⟨.pq, y⟩ ⟨.pq, last⟩)
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1) {v : ValidatorIndex}
    (inside : v.toNat < fin.validators.data.size)
    (weighed : v ∈ heldCoreSets fin (Nat.le_refl _) ∨
      (slashedFlagAt fin v.toNat).getD false = false) :
    runSum (stepDebit v.toNat) run + runSum (stepFine v.toNat) run ≤
      duePenalty state fin v + newPenalty fin last v := by
  have shallow := setup.shallow
  have found := Array.getElem?_eq_getElem inside
  set o := fin.validators.data[v.toNat]
  cases flag : o.slashed with
  | true =>
    have held : v ∈ heldCoreSets fin (Nat.le_refl _) := weighed.resolve_right (by
      simp [slashedFlagAt, found, flag])
    refine (debit_slashed setup run found flag).trans (le_trans ?_ (Nat.le_add_right _ _))
    split
    · rename_i due
      have shown : pinCorrelationDue state fin v = true := by
        simp only [pinCorrelationDue, found, Option.any_some, flag, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        dsimp only at due
        exact ⟨due.1, by omega⟩
      unfold duePenalty
      rw [ite_eq_left ⟨held, shown⟩]
    · exact Nat.zero_le _
  | false =>
    obtain ⟨debits, fines⟩ := debit_unslashed setup run (by dsimp only; omega) found flag
    refine le_trans ?_ (Nat.le_add_left _ _)
    have largest := Nat.div_le_div_right
      (c := (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat)
      (capAt_le_izar setup.genesis history setup.caps setup.order
        (show Fork.izar ≤ Fork.pq by decide) v.toNat)
    by_cases marked : (slashedFlagAt y v.toNat).getD false = true
    · have late : (slashedFlagAt last v.toNat).getD false = true := flag_kept tail marked
      dsimp only at debits fines
      rw [ite_eq_left marked] at debits fines
      unfold newPenalty slashUnit
      rw [ite_eq_left ⟨by simp [slashedFlagAt, found, flag], late⟩]
      omega
    · dsimp only at debits fines
      rw [ite_eq_right marked] at debits fines
      omega

/-! ## One branch -/

/-- **The moves of the validators that one branch weighs.**

`K` are validators in cores that the branch holds.

Either the branch ends by the call's epoch, or an earlier state of it holds those cores.

`own` are core members of `fin` that no later orbit holds, and each has its own terms.

Any other validator has shares `up` and `down`, as an entrant.

Each also has its share of the landings, its other shared credits `sh`, and its penalties. -/
theorem branch_moves (setup : Setup history state) (estimated : Estimated config state fin)
    -- Each core update of the window reads a churn of at most `churn`.
    {churn : ℕ} (limited : LimitsWithin config checks state fin churn)
    -- The outside terms of the entrants skip `skip`.
    {own skip : Finset ValidatorIndex} (skipped : skip ⊆ own)
    -- The validators of `own` are core members of `fin`.
    (held : own ⊆ heldCoreSets fin (Nat.le_refl _))
    {split last call : BeaconState preset .pq}
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (low : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch call).toNat)
    (high : (getCurrentEpoch call).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (K : Finset ValidatorIndex)
    -- A core member of `fin` that is not in `own` came back by one of the last two updates.
    (support : ((getCurrentEpoch last).toNat ≤ (getCurrentEpoch state).toNat ∧
        K ⊆ heldCoreSets last (Nat.le_refl _) ∧
          ∀ v ∈ K, v ∈ heldCoreSets fin (Nat.le_refl _) → v ∈ own) ∨
      ∀ (m : BeaconState preset .pq) (head : Run config checks ⟨.pq, split⟩ ⟨.pq, m⟩)
        (rest : Run config checks ⟨.pq, m⟩ ⟨.pq, last⟩), run = head.append rest →
        (getCurrentEpoch m).toNat + 1 = (getCurrentEpoch last).toNat →
          K ⊆ heldCoreSets m (Nat.le_refl _) ∧
            ∀ v ∈ K, v ∈ heldCoreSets fin (Nat.le_refl _) → v ∈ own ∨
              (getCurrentEpoch fin).toNat + 2 ≤ (getCurrentEpoch m).toNat ∧
                v ∈ coreSetAt m (Nat.le_refl _) (getCurrentEpoch m + 1) ∧
                v ∉ coreSetAt m (Nat.le_refl _) (getPreviousEpoch m))
    -- No orbit that the window writes holds a validator of `own` at a later end.
    (apart : ∀ v ∈ K, v ∈ own → Apart (fromFin.append run) v.toNat) :
    ∃ up down sh : ValidatorIndex → ℕ,
      (∀ v ∈ K,
        run.keyEndRise v.toNat ≤ (if v ∈ own then
            pinMemberRise config (Nat.le_refl _) state fin (pinDepth state fin - 1) v.toNat
            else up v) + pinInflowShare call fin v.toNat + sh v ∧
        run.keyEndFall v.toNat ≤ (if v ∈ own then
            pinMemberFall config (Nat.le_refl _) state fin (pinDepth state fin - 1) v.toNat
            else down v) + duePenalty state fin v + newPenalty fin last v) ∧
      ∑ v ∈ K, sh v ≤
        pinSharedRise config (Nat.le_refl _) state fin (pinDepth state fin - 1) ∧
      -- The entrants' rises are within `entrantMoves`.
      ∑ v ∈ K.filter (· ∉ own), up v ≤
        (entrantMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1) churn skip).1 ∧
      -- So are their falls.
      ∑ v ∈ K.filter (· ∉ own), down v ≤
        (entrantMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1) churn skip).2 := by
  classical
  have shallow := setup.shallow
  have callLow := setup.call
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  dsimp only at finSplit
  by_cases cross : (getCurrentEpoch split).toNat < (getCurrentEpoch last).toNat
  swap
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun v _ => ?_, by simp, by simp, by simp⟩
    obtain ⟨rises, falls⟩ := keyEnd_zero run (by dsimp only; omega) v.toNat
    rw [rises, falls]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨⟨fm, m⟩, ⟨fy, y⟩, head, ok, tail, joined, next, same⟩ := last_end run cross
  obtain rfl : fm = .pq := PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps head.chainSteps)
  obtain rfl : fy = .pq := PinBranchDrift.eq_pq_of_le
    (fork_le_of_chainSteps (head.snoc (.slot ok)).chainSteps)
  dsimp only at next same
  set pre := fromFin.append head
  set r := pre.snoc (Step.slot (checks := checks) ok) with rEq
  have early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat := by omega
  have short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1 := by omega
  have crossM : getCurrentEpoch m < getCurrentEpoch y := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The branch's moves are within those of the whole run up to its last epoch end.
  have within : ∀ i, run.keyEndRise i ≤ r.keyEndRise i ∧ run.keyEndFall i ≤ r.keyEndFall i := by
    intro i
    obtain ⟨rises, falls⟩ := keyEnd_zero tail (by dsimp only; omega) i
    have whole : r = fromFin.append (head.snoc (.slot ok)) := rfl
    rw [joined, whole, Run.keyEndRise_append, Run.keyEndRise_append, Run.keyEndFall_append,
      Run.keyEndFall_append]
    omega
  -- The cores come from a start of that run, within the call's epoch.
  obtain ⟨x, part, rest, parts, inWindow, cores, back⟩ : ∃ (x : BeaconState preset .pq)
      (part : Run config checks ⟨.pq, fin⟩ ⟨.pq, x⟩) (rest : Run config checks ⟨.pq, x⟩ ⟨.pq, y⟩),
      r = part.append rest ∧ (getCurrentEpoch x).toNat ≤ (getCurrentEpoch state).toNat ∧
        K ⊆ heldCoreSets x (Nat.le_refl _) ∧
          ∀ v ∈ K, v ∈ heldCoreSets fin (Nat.le_refl _) → v ∈ own ∨
            (getCurrentEpoch fin).toNat + 2 ≤ (getCurrentEpoch x).toNat ∧
              v ∈ coreSetAt x (Nat.le_refl _) (getCurrentEpoch x + 1) ∧
              v ∉ coreSetAt x (Nat.le_refl _) (getPreviousEpoch x) := by
    rcases support with ⟨inside, cores, back⟩ | support
    · refine ⟨y, r, .nil, rfl, by omega, ?_, fun v inK old => .inl (back v inK old)⟩
      rw [← held_same_epoch setup.window tail (by omega)]
      exact cores
    · obtain ⟨cores, back⟩ :=
        support m head ((Run.nil.snoc (.slot ok)).append tail)
          (by rw [joined, Run.append_assoc]; rfl) (by omega)
      exact ⟨m, pre, Run.nil.snoc (.slot ok), rfl, early, cores, back⟩
  obtain ⟨up, down, others, ups, downs⟩ : ∃ up down : ValidatorIndex → ℕ,
      (∀ v ∈ K, v ∉ own →
        (∃ o, fin.validators.data[v.toNat]? = some o ∧ o.slashed = false) ∧
        Present config ⟨.pq, fin⟩ v.toNat ((getCurrentEpoch state).toNat + 1) ∧
        r.keyEndRise v.toNat ≤ up v + runSum (stepShared v.toNat) r ∧
        r.keyEndFall v.toNat ≤ down v + runSum (stepDebit v.toNat) r) ∧
      ∑ v ∈ K.filter (· ∉ own), up v ≤
        (entrantMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1) churn skip).1 ∧
      ∑ v ∈ K.filter (· ∉ own), down v ≤
        (entrantMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1) churn skip).2 := by
    by_cases several : 2 ≤ pinDepth state fin - 1
    · obtain ⟨E, up, down, cover, returns, facts, ups, downs⟩ := entrants_total setup estimated
        limited skipped several pre ok early short crossM part rest parts inWindow
      have sub : K.filter (· ∉ own) ⊆ E := fun v member => by
        obtain ⟨inK, out⟩ := Finset.mem_filter.mp member
        rcases cover v (cores inK) with old | mine | inE
        · rcases back v inK old with mine | ⟨late, inNext, outPrevious⟩
          · exact absurd mine out
          · exact (returns late v inNext outPrevious).resolve_left out
        · exact absurd mine out
        · exact inE
      exact ⟨up, down, fun v inK out => facts v (sub (Finset.mem_filter.mpr ⟨inK, out⟩)),
        (Finset.sum_le_sum_of_subset sub).trans ups,
        (Finset.sum_le_sum_of_subset sub).trans downs⟩
    · -- With one epoch end the branch holds only the cores of `fin`.
      have fx := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps part.chainSteps)
      dsimp only at fx
      have none : ∀ v ∈ K, v ∈ own := fun v inK => by
        have old : v ∈ heldCoreSets fin (Nat.le_refl _) := by
          rw [← held_same_epoch setup.window part (by unfold pinDepth at several; omega)]
          exact cores inK
        rcases back v inK old with mine | ⟨late, -⟩
        · exact mine
        · unfold pinDepth at several
          omega
      have empty : K.filter (· ∉ own) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun v inK out => out (none v inK)
      exact ⟨fun _ => 0, fun _ => 0, fun v inK out => absurd (none v inK) out,
        by simp, by simp⟩
  -- Each validator of `K` is in the registry of `fin`, and it can't withdraw in the window.
  have here : ∀ v ∈ K, v.toNat < fin.validators.data.size ∧
      Present config ⟨.pq, fin⟩ v.toNat (getCurrentEpoch call).toNat ∧
      (v ∈ heldCoreSets fin (Nat.le_refl _) ∨ (slashedFlagAt fin v.toNat).getD false = false) := by
    intro v inK
    by_cases core : v ∈ own
    · obtain ⟨inside, present⟩ := core_present setup estimated (held core)
      exact ⟨inside, present.mono high, .inl (held core)⟩
    · obtain ⟨⟨o, found, clean⟩, present, -⟩ := others v inK core
      exact ⟨(Array.getElem?_eq_some_iff.mp found).1, present.mono (by omega),
        .inr (by simp [slashedFlagAt, found, clean])⟩
  set P := K.image UInt64.toNat with PEq
  have ofP : ∀ i ∈ P, ∃ v ∈ K, v.toNat = i := fun i member => Finset.mem_image.mp member
  have insideP : ∀ i ∈ P, i < fin.validators.data.size := fun i member => by
    obtain ⟨v, inK, rfl⟩ := ofP i member
    exact (here v inK).1
  have paid := shared_rest setup estimated pre ok early short P insideP
    fun i member {k} first second v found => by
      obtain ⟨w, inK, rfl⟩ := ofP i member
      have kEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps second.chainSteps)
      dsimp only at kEpoch
      obtain ⟨o, read, later⟩ := ((here w inK).2.1).withdrawable setup.genesis history first
        (Nat.le_refl _) setup.delays setup.twoSlots (by omega)
      obtain rfl := Option.some.inj (found.symm.trans read)
      exact UInt64.lt_iff_toNat_lt.mp later
  have tolls := toll_total setup estimated pre ok early short P insideP
  refine ⟨up, down, fun v => runSum (stepDeposit v.toNat) r + runSum (stepReward v.toNat) r +
    runSum (stepWhistle v.toNat) r + runSum (stepToll v.toNat) r, fun v inK => ?_, ?_, ups, downs⟩
  · obtain ⟨inside, present, weighed⟩ := here v inK
    obtain ⟨riseLe, fallLe⟩ := within v.toNat
    have shares := shared_split setup r v.toNat
    have landed := landed_le_share setup r (last := call) (by omega) high estimated.deep
      (not_charged setup present)
    have penalties := debit_le setup r tail short inside weighed
    by_cases core : v ∈ own
    · obtain ⟨rises, falls⟩ : r.keyEndRise v.toNat ≤ _ ∧ r.keyEndFall v.toNat ≤ _ :=
        member_moves setup pre ok early short crossM inside (present.mono (by omega))
          fun first second closed lt far => apart v inK core first (second.append tail)
            (by rw [joined, Run.append_assoc, Run.append_assoc, ← closed]; rfl)
            (UInt64.lt_iff_toNat_lt.mpr (by
              have := UInt64.lt_iff_toNat_lt.mp lt
              dsimp only at this ⊢
              omega)) far
      rw [ite_eq_left core, ite_eq_left core]
      rw [← rEq] at rises falls
      beta_reduce
      exact ⟨by omega, by omega⟩
    · obtain ⟨-, -, rises, falls⟩ := others v inK core
      rw [ite_eq_right core, ite_eq_right core]
      beta_reduce
      exact ⟨by omega, by omega⟩
  · refine (le_of_eq (sum_toNat_image K fun i => runSum (stepDeposit i) r +
      runSum (stepReward i) r + runSum (stepWhistle i) r + runSum (stepToll i) r)).trans ?_
    rw [← PEq]
    simp only [Finset.sum_add_distrib]
    unfold pinSharedRise
    exact Nat.add_le_add paid tolls

end EthLib.Consensus.PinMove
