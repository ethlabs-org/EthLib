module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# The pin's partial-due keys in the ledger bridge

From PQ within depth 4, the bridge charges a key with a partial due at `fin` at most its falls.

It is in no removed set, so the call's allowance needs no due term (pq-orbit-swarm task 333).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A partial-due key is priced at its split balance: it is outside the cohort. -/
theorem pinPrice_of_due {split pulled fin : BeaconState preset fork} {v : ValidatorIndex}
    (due : pinDueMember pulled fin v.toNat = true) :
    pinPrice split pulled fin v = balanceAt split v.toNat := by
  simp only [pinPrice, pinDueMember_disjoint due, Bool.false_eq_true, ↓reduceIte]

/-- A slashed removal is a held core member slashed at the branch's last state.

With every held core member unslashed there, a branch has no slashed removal. -/
theorem pinSlashedOut_eq_empty {pq : .pq ≤ fork} {split last : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} {departed slashedOut : Finset ValidatorIndex}
    (classified : PinCreditsClassified pq split last updates departed slashedOut)
    (clean : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets last pq,
      (slashedFlagAt last v.toNat).getD false = false) :
    slashedOut = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun v member => ?_
  obtain ⟨held, flag⟩ := classified.2.2 v member
  rw [clean v held] at flag
  cases flag

/-- From PQ within depth 4, a key with a partial due at `fin` does not depart on a branch. -/
theorem not_pinDeparted_of_due {g : ForkedBeaconState preset}
    {fin split pulled last : BeaconState preset fork} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, fin⟩)
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toLast : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (window : RingWindow preset) (exitWindow : preset.SeedLookaheadAtLeastThree)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (shallow : pinDepth pulled fin ≤ 4)
    (near : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {v : ValidatorIndex} (due : pinDueMember pulled fin v.toNat = true) :
    ¬ PinDeparted pq split last v := by
  rintro ⟨held, wl, foundL, -, lowerX, upperX⟩
  have cohort := pinDueMember_disjoint due
  simp only [pinDueMember, Bool.and_eq_true] at due
  obtain ⟨-, atFin⟩ := due
  obtain ⟨w0, found0, after0⟩ : ∃ w0, fin.validators.data[v.toNat]? = some w0 ∧
      (getCurrentEpoch fin).toNat < w0.exitEpoch.toNat := by
    cases read : fin.validators.data[v.toNat]? with
    | none => simp [read] at atFin
    | some w0 =>
      simp only [read, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at atFin
      exact ⟨w0, rfl, UInt64.lt_iff_toNat_lt.mp atFin.2⟩
  -- The epochs of the window.
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toSplit.chainSteps)
  have splitPulled :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  have depth : (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤ 4 := shallow
  by_cases far : w0.exitEpoch = FAR_FUTURE_EPOCH
  swap
  · -- An exit assigned at `fin` stays on both branches, and outside the cohort it is after the
    -- epoch after the call's, so after the branch's last epoch.
    obtain ⟨wl', readL, keptL⟩ :=
      ((toSplit.append toLast).registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).validators _
        w0 found0
    rw [foundL, Option.some.injEq] at readL
    subst readL
    obtain ⟨wp, readP, keptP⟩ :=
      ((toSplit.append toPulled).registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).validators
        _ w0 found0
    have exitL := keptL.exitEpoch far
    have exitP := keptP.exitEpoch far
    simp only [pinCohortMember, readP, Option.any_some, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Nat.not_lt, Nat.not_le] at cohort
    rw [exitP] at cohort
    rw [exitL] at upperX
    rcases cohort with early | late <;> omega
  -- An exit assigned after `fin` is after the epochs that `fin` fixes, which cover the window.
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have fixedN := activityFixedEpoch_toNat fin
  have lookahead : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := exitWindow
  have smallL := PinBranchDrift.epoch_twice_lt twoSlots last
  have keptL := activeKept_of_chainSteps_of_pq (toSplit.append toLast).chainSteps (Nat.le_trans
    (by decide) pq)
  have keptS := activeKept_of_chainSteps_of_pq toSplit.chainSteps (Nat.le_trans (by decide) pq)
  have fixedX : wl.exitEpoch ≤ activityFixedEpoch fin := by
    rw [UInt64.le_iff_toNat_le, fixedN]
    omega
  -- The key is active at `fin` at some epoch before its exit on the branch.
  obtain ⟨E, beforeX, activeE⟩ : ∃ E : Epoch, E.toNat < wl.exitEpoch.toNat ∧
      isActiveAt fin E v.toNat = true := by
    rcases Finset.mem_union.mp held with heldS | heldL
    · have wf := AttestingSetsWellFormed.of_run_of_lt window.seedRoom (history.append toSplit)
        genesisBefore
      have cur := (getCurrentEpoch split).toNat_lt
      obtain ⟨E, member, small⟩ : ∃ E : Epoch, v ∈ coreSetAt split pq E ∧
          E.toNat ≤ (getCurrentEpoch split).toNat + 1 := by
        simp only [heldCoreSets, Finset.mem_union] at heldS
        rcases heldS with (prev | now) | next
        · refine ⟨_, prev, ?_⟩
          rw [getPreviousEpoch_toNat]
          omega
        · exact ⟨_, now, by omega⟩
        · refine ⟨_, next, ?_⟩
          rw [UInt64.toNat_add, UInt64.toNat_one]
          omega
      have activeS := PinBranchDrift.active_of_coreSetAt pq wf member
      have fixedE : E ≤ activityFixedEpoch fin := by
        rw [UInt64.le_iff_toNat_le, fixedN]
        omega
      exact ⟨E, by omega, (keptS E fixedE v.toNat).symm.trans activeS⟩
    · have wf := AttestingSetsWellFormed.of_run_of_lt window.seedRoom
        ((history.append toSplit).append toLast) genesisBefore
      obtain ⟨E, member⟩ : ∃ E : Epoch, v ∈ coreSetAt last pq E := by
        simp only [heldCoreSets, Finset.mem_union] at heldL
        rcases heldL with (prev | now) | next
        · exact ⟨_, prev⟩
        · exact ⟨_, now⟩
        · exact ⟨_, next⟩
      have activeL := PinBranchDrift.active_of_coreSetAt pq wf member
      obtain ⟨w, read, activeW⟩ := isActiveAt_eq_true_iff.mp activeL
      rw [foundL, Option.some.injEq] at read
      subst read
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeW
      have beforeE := UInt64.lt_iff_toNat_lt.mp activeW.2
      have fixedE : E ≤ activityFixedEpoch fin := by
        rw [UInt64.le_iff_toNat_le, fixedN]
        omega
      exact ⟨E, beforeE, (keptL E fixedE v.toNat).symm.trans activeL⟩
  -- So it is active at `fin` at its exit epoch on the branch, which the branch contradicts.
  obtain ⟨w, read, activeW⟩ := isActiveAt_eq_true_iff.mp activeE
  rw [found0, Option.some.injEq] at read
  subst read
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeW
  have activated := UInt64.le_iff_toNat_le.mp activeW.1
  have farN : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have atFinX : isActiveAt fin wl.exitEpoch v.toNat = true := by
    refine isActiveAt_eq_true_iff.mpr ⟨w0, found0, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
    rw [far]
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have atLastX : isActiveAt last wl.exitEpoch v.toNat = false := by
    simp [isActiveAt, foundL, isActiveValidator]
  rw [keptL _ fixedX v.toNat, atFinX] at atLastX
  cases atLastX

/-- From PQ within depth 4, a partial-due key is in no removed set of either branch.

The removed sets are the departures and the slashed removals that the ledger bridge credits.

So the bridge charges such a key only through admissions and displacements.

There it enters as its split price less its input balance: a rise is nonpositive. -/
theorem pinDue_not_removed {g : ForkedBeaconState preset}
    {fin split pulled counted : BeaconState preset fork} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, fin⟩)
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    (window : RingWindow preset) (exitWindow : preset.SeedLookaheadAtLeastThree)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (shallow : pinDepth pulled fin ≤ 4)
    (later : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (cleanA : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false)
    {updatesA updatesB : List (BeaconState preset fork)}
    {departedA slashedA departedB slashedB : Finset ValidatorIndex}
    (creditsA : PinCreditsClassified pq split pulled updatesA departedA slashedA)
    (creditsB : PinCreditsClassified pq split counted updatesB departedB slashedB)
    {v : ValidatorIndex} (due : pinDueMember pulled fin v.toNat = true) :
    v ∉ departedA ∪ slashedA ∧ v ∉ departedB ∪ slashedB := by
  rw [pinSlashedOut_eq_empty creditsA cleanA, pinSlashedOut_eq_empty creditsB cleanB,
    Finset.union_empty, Finset.union_empty]
  refine ⟨fun member => ?_, fun member => ?_⟩
  · exact not_pinDeparted_of_due pq genesis history toSplit toPulled toPulled window exitWindow
      twoSlots shallow (by omega) due (creditsA.2.1 v member)
  · exact not_pinDeparted_of_due pq genesis history toSplit toPulled toCounted window exitWindow
      twoSlots shallow later due (creditsB.2.1 v member)

/-- A key that the bridge admits or displaces enters at its price less its input balance.

That is at most its fall below the price, and nonpositive when it rose. -/
theorem pinBridge_entry_le_fall (price input : ℕ) :
    (price : ℤ) - input ≤ ((price - input : ℕ) : ℤ) := by
  omega

/-- **From PQ within depth 4, the bridge charges a partial-due key at most its positive fall.**

It is an allocation inside `BridgeFits`, under the hypotheses that `BridgeFits` takes.

The key's admissions are at most its falls, and it is in no removed set and takes no credit. -/
theorem pinDue_bridge_allocation {g : ForkedBeaconState preset}
    {fin split pulled counted : BeaconState preset fork} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, fin⟩)
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    (window : RingWindow preset) (exitWindow : preset.SeedLookaheadAtLeastThree)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (shallow : pinDepth pulled fin ≤ 4)
    (later : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (cleanA : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false)
    {updatesA updatesB : List (BeaconState preset fork)}
    {departedA slashedA departedB slashedB : Finset ValidatorIndex}
    (creditsA : PinCreditsClassified pq split pulled updatesA departedA slashedA)
    (creditsB : PinCreditsClassified pq split counted updatesB departedB slashedB)
    {v : ValidatorIndex} (due : pinDueMember pulled fin v.toNat = true) :
    (∀ input : ℕ, (pinPrice split pulled fin v : ℤ) - input ≤
        ((balanceAt split v.toNat - input : ℕ) : ℤ)) ∧
      v ∉ departedA ∪ slashedA ∧ v ∉ departedB ∪ slashedB ∧
      (∀ u ∈ updatesA, v ∈ updateRead pq u → leftCandidates u (getCurrentEpoch u + 2) v = false) ∧
      (∀ u ∈ updatesB, v ∈ updateRead pq u →
        leftCandidates u (getCurrentEpoch u + 2) v = false) := by
  -- At its split price an admission is at most a fall, and no removal means no credit.
  obtain ⟨outA, outB⟩ := pinDue_not_removed pq genesis history toSplit toPulled toCounted window
    exitWindow twoSlots shallow later cleanA cleanB creditsA creditsB due
  refine ⟨fun input => pinPrice_of_due due ▸ pinBridge_entry_le_fall _ input, outA, outB,
    fun u member read => ?_, fun u member read => ?_⟩
  · cases left : leftCandidates u (getCurrentEpoch u + 2) v
    · rfl
    · exact absurd (Finset.mem_union.mpr (creditsA.1 u member v read left)) outA
  · cases left : leftCandidates u (getCurrentEpoch u + 2) v
    · rfl
    · exact absurd (Finset.mem_union.mpr (creditsB.1 u member v read left)) outB

/-! ### Illustrations of the allocation

These are numeral identities: they read neither `pinLedgerBridge`, `pinPrice` nor a preset's run.

The check that fails without the lemma is its `shallow` hypothesis. -/

/-- A due key that rose from 32 to 2,048 ETH enters a later admission at `-2,016` ETH.

Reading the rise as a positive charge would give `+2,016` ETH. -/
theorem pinDue_rise_enters_negative :
    ((32 : ℕ) : ℤ) - (2048 : ℕ) = -2016 ∧ ((32 : ℕ) : ℤ) - (2048 : ℕ) ≠ 2016 := by decide

/-- A due key that fell from 2,048 to 32 ETH enters at its fall, 2,016 ETH.

Task 322's envelope pays only the partial-payment part; other falls stay inside `BridgeFits`. -/
theorem pinDue_fall_enters_at_fall :
    ((2048 : ℕ) : ℤ) - (32 : ℕ) = ((2048 - 32 : ℕ) : ℤ) := by decide

/-- Mainnet and minimal both look ahead 4 epochs, `MAX_SEED_LOOKAHEAD`. -/
theorem pinDue_lookahead_presets :
    Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 ∧ Preset.minimal.MAX_SEED_LOOKAHEAD.toNat = 4 := by
  decide

/-- At depth 4 the last state is at most 3 epochs after `fin`; a later exit is `1 + 4` after.

A window of depth 6 reaches `fin`'s plus 5 on both presets, so the argument fails past depth 5. -/
theorem pinDue_exit_after_window :
    (4 - 2) + 1 < 1 + Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat ∧
      ¬ ((6 - 2) + 1 < 1 + Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat) ∧
      (4 - 2) + 1 < 1 + Preset.minimal.MAX_SEED_LOOKAHEAD.toNat ∧
      ¬ ((6 - 2) + 1 < 1 + Preset.minimal.MAX_SEED_LOOKAHEAD.toNat) := by
  decide

end EthLib.Consensus.Models.Network
