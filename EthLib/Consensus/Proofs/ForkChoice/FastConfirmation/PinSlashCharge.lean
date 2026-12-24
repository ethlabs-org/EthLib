module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCoreLedger
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyEnds
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBridgeBound
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.StoredBound
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# The correlation penalties of slashed core members, against the reserve

A slashed validator pays a penalty half a slashings vector before it can withdraw.

That epoch is fixed when it is slashed.

So a core member pays it at most once on each branch of the pin.

A member slashed after the finalized state pays it long after the pin's window.

A member that the finalized state holds as slashed was already in one of its cores.

Slashed validators never enter a core, they only stay until they exit.

So `pinCorrelation`, read at the finalized state, covers every such penalty on both branches.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

namespace PinSlashCharge

/-- After the genesis epoch, the held cores of the pin are those of the core ledger. -/
theorem heldCoreSets_eq_heldCores (pq : .pq ≤ fork) {state : BeaconState preset fork}
    (positive : 0 < (getCurrentEpoch state).toNat) :
    heldCoreSets state pq = heldCores pq state := by
  have previous : getPreviousEpoch state = getCurrentEpoch state - 1 := UInt64.toNat_inj.mp (by
    rw [getPreviousEpoch_toNat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_one]; omega)), UInt64.toNat_one])
  unfold heldCoreSets heldCores
  rw [previous]
  rfl

/-- A held core member is in a core of an epoch up to the next one. -/
theorem core_of_held {pq : .pq ≤ fork} {state : BeaconState preset fork} {v : ValidatorIndex}
    (held : v ∈ heldCoreSets state pq) :
    ∃ t : Epoch, v ∈ coreSetAt state pq t ∧ t.toNat ≤ (getCurrentEpoch state).toNat + 1 := by
  simp only [heldCoreSets, Finset.mem_union] at held
  rcases held with (previous | current) | next
  · exact ⟨_, previous, by rw [getPreviousEpoch_toNat]; omega⟩
  · exact ⟨_, current, by omega⟩
  · exact ⟨_, next, by rw [UInt64.toNat_add, UInt64.toNat_one]; omega⟩

/-- **A slashed validator that a later state holds in a core was already in a core.**

An update admits only unslashed candidates, and a slashed validator stays slashed. -/
theorem heldCoreSets_of_slashed {g : ForkedBeaconState preset} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) {fin later : BeaconState preset fork}
    (history : Run config checks g ⟨fork, fin⟩)
    (run : Run config checks ⟨fork, fin⟩ ⟨fork, later⟩)
    (positive : 0 < (getCurrentEpoch fin).toNat) {v : ValidatorIndex} {w : Validator}
    (found : fin.validators.data[v.toNat]? = some w) (slashed : w.slashed = true)
    (held : v ∈ heldCoreSets later pq) : v ∈ heldCoreSets fin pq := by
  have epochs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  dsimp only at epochs
  rw [heldCoreSets_eq_heldCores pq positive]
  rw [heldCoreSets_eq_heldCores pq (by omega)] at held
  obtain ⟨updates, ledger, -, -⟩ := Run.coreLedger_of_genesis caps window.lookahead window.three pq
    genesis (fun _ => order) history run
  rcases ledger.covered v held with old | ⟨u, member, admitted⟩
  · exact old
  exfalso
  obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨m, input, -, ⟨toM⟩⟩ := ledger.onRun j h
  obtain ⟨-, -, -, flags, -⟩ := input.facts pq
  obtain ⟨_, _, _, _, _, _, _, updated⟩ := input
  have computed := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at computed
  obtain ⟨-, written⟩ := PinBridge.written_live window.lookahead computed
  obtain ⟨entrant, read, -, clean, -⟩ := written v admitted
  obtain ⟨kept, foundM, flagM⟩ := toM.slashedPersistence v.toNat w found slashed
  have foundM : m.validators.data[v.toNat]? = some kept := foundM
  have same := flags v.toNat
  simp [slashedFlagAt, read, clean, foundM, flagM] at same

/-- **A slashing penalty that a pin branch charges is one that the finalized state shows.**

Take a member of a core that the branch reads, and an epoch end that charges its penalty.

The finalized state holds it in a core, slashed, with the withdrawable epoch that fixes the end.

The balance it can lose there is at most its stored maximum. -/
theorem slashDue_facts {g : ForkedBeaconState preset} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (seed : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {fin z later : BeaconState preset fork} (history : Run config checks g ⟨fork, fin⟩)
    (run : Run config checks ⟨fork, fin⟩ ⟨fork, later⟩)
    (toZ : Run config checks ⟨fork, fin⟩ ⟨fork, z⟩)
    (positive : 0 < (getCurrentEpoch fin).toNat)
    (near : (getCurrentEpoch z).toNat ≤ (getCurrentEpoch fin).toNat + 2) {v : ValidatorIndex}
    {t : Epoch} (member : v ∈ coreSetAt later pq t) (held : v ∈ heldCoreSets later pq)
    (reach : t.toNat ≤ (getCurrentEpoch fin).toNat + 3)
    (due : PinBranchDrift.pinSlashDue ⟨fork, z⟩ v.toNat ≠ 0) :
    ∃ w, fin.validators.data[v.toNat]? = some w ∧ w.slashed = true ∧ v ∈ heldCoreSets fin pq ∧
      (getCurrentEpoch z).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 =
        w.withdrawableEpoch.toNat ∧
      PinBranchDrift.pinSlashDue ⟨fork, z⟩ v.toNat ≤ PinTerms.capAt ⟨fork, fin⟩ v.toNat := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨last, foundZ, charged⟩ : ∃ last, z.validators.data[v.toNat]? = some last ∧
      SlashingPenaltyDue preset (getCurrentEpoch z) last := by
    cases foundZ : z.validators.data[v.toNat]? with
    | none => simp [PinBranchDrift.pinSlashDue, foundZ] at due
    | some last =>
      by_cases charged : SlashingPenaltyDue preset (getCurrentEpoch z) last
      · exact ⟨last, rfl, charged⟩
      · simp [PinBranchDrift.pinSlashDue, foundZ, charged] at due
  obtain ⟨flagZ, dueEpoch⟩ := charged
  -- The due epoch, as a number: neither side wraps.
  have dueNat : (getCurrentEpoch z).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 =
      last.withdrawableEpoch.toNat := by
    have small := PinBranchDrift.epoch_twice_lt twoSlots z
    have bounded := preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat_lt
    rw [← dueEpoch, UInt64.toNat_add, UInt64.toNat_div, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  -- The finalized state fixes the activity of the core's epoch, so it holds the member.
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have wellFormed : AttestingSetsWellFormed later :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom (history.append run) early
  have active := PinBranchDrift.active_of_coreSetAt pq wellFormed member
  have fixed : t ≤ activityFixedEpoch fin := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := t.toNat_lt
    omega
  rw [activeKept_of_chainSteps_of_pq run.chainSteps izar t fixed v.toNat] at active
  obtain ⟨w, found, -⟩ := isActiveAt_eq_true_iff.mp active
  -- It was slashed there: a later slashing comes with a withdrawable epoch past the window.
  have slashed : w.slashed = true := by
    by_contra flag
    have clean : w.slashed = false := by simpa using flag
    have far := (toZ.newly_slashed_withdrawableEpoch_of_caps caps withdrawDelay v.toNat w last
      found foundZ clean flagZ).2
    dsimp only at far
    omega
  have assigned := run_slashed_exit_assigned history genesis caps withdrawDelay v.toNat w found
    slashed
  have same := (toZ.slashed_withdrawable_eq_of_assigned caps v.toNat w last found foundZ slashed
    assigned).2
  refine ⟨w, found, slashed, heldCoreSets_of_slashed pq genesis caps order window history run
    positive found slashed held, by rw [← same]; exact dueNat, ?_⟩
  -- The effective balance at the end is within the stored maximum, which the run keeps.
  have own := UInt64.le_iff_toNat_le.mp
    ((history.append toZ).effectiveBalance_le_maxEffectiveBalance genesis caps izar last
      (Array.mem_of_getElem? foundZ))
  obtain ⟨other, readZ, kept⟩ := toZ.maxEffectiveBalance_eq izar found
  obtain rfl : last = other := Option.some.inj (foundZ.symm.trans readZ)
  have lostEq : PinBranchDrift.pinSlashDue ⟨fork, z⟩ v.toNat = last.effectiveBalance.toNat := by
    have charged : SlashingPenaltyDue preset (getCurrentEpoch z) last := ⟨flagZ, dueEpoch⟩
    simp [PinBranchDrift.pinSlashDue, effectiveAt, foundZ, charged]
  have capEq : PinTerms.capAt ⟨fork, fin⟩ v.toNat = w.maxEffectiveBalance.toNat := by
    simp [PinTerms.capAt, found, withdrawalMaxEffectiveBalance, izar]
  rw [lostEq, capEq, ← kept]
  exact own

/-- **An amount that a run reads at one epoch only is counted at most once.** -/
theorem endAmount_once_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) (E M : ℕ)
    (once : ∀ (z w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks z = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z.state < getCurrentEpoch w.state →
        f z w ≠ 0 → (getCurrentEpoch z.state).toNat = E ∧ f z w ≤ M) :
    run.endAmount (fun z w => (f z w : ℤ)) ≤
      if E < (getCurrentEpoch y.state).toNat then (M : ℤ) else 0 := by
  induction run with
  | nil =>
    simp only [Run.endAmount]
    split <;> omega
  | @snoc middle last pre step ih =>
    have before := ih fun z w computed member => once z w computed (.earlier member step)
    have le := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (.single step.chainStep))
    have grow : (if E < (getCurrentEpoch middle.state).toNat then (M : ℤ) else 0) ≤
        if E < (getCurrentEpoch last.state).toNat then (M : ℤ) else 0 := by
      split <;> split <;> omega
    simp only [Run.endAmount]
    cases step with
    | block =>
      simp only [Step.endAmount, add_zero]
      exact before.trans grow
    | slot ok =>
      simp only [Step.endAmount]
      split
      · rename_i crossing
        by_cases zero : f middle last = 0
        · rw [zero, Nat.cast_zero, add_zero]
          exact before.trans grow
        · obtain ⟨same, small⟩ := once middle last ok (.last pre (Step.slot ok)) crossing zero
          have more := UInt64.lt_iff_toNat_lt.mp crossing
          rw [ite_eq_right (show ¬ E < (getCurrentEpoch middle.state).toNat by omega)] at before
          rw [ite_eq_left (show E < (getCurrentEpoch last.state).toNat by omega)]
          have small : ((f middle last : ℕ) : ℤ) ≤ M := by exact_mod_cast small
          linarith
      · rw [add_zero]
        exact before.trans grow

/-- The cores whose members the two branches of a pin weigh.

They are the cores that the split and the call hold, and the counted state's last two. -/
def slashSupport (pq : .pq ≤ fork) (split pulled counted : BeaconState preset fork) :
    Finset ValidatorIndex :=
  heldCoreSets split pq ∪ heldCoreSets pulled pq ∪
    (coreSetAt counted pq (getPreviousEpoch counted) ∪
      coreSetAt counted pq (getCurrentEpoch counted))

/-- What a member of the weighed cores can lose at an epoch end to its slashing penalty. -/
def slashLost (support : Finset ValidatorIndex) (v : ValidatorIndex)
    (z _w : ForkedBeaconState preset) : ℕ :=
  if v ∈ support then PinBranchDrift.pinSlashDue z v.toNat else 0

/-- **The slashing penalties of both branches fit `pinCorrelation`, once per member.** -/
theorem slashLost_le_correlation {g : ForkedBeaconState preset} (pq : .pq ≤ Fork.pq)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (seed : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {fin split pulled counted : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, fin⟩) (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (positive : 0 < (getCurrentEpoch fin).toNat)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch fin).toNat + 2)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (U : Finset ValidatorIndex) :
    ∑ v ∈ U, max
        (runA.endAmount fun z w => (slashLost (slashSupport pq split pulled counted) v z w : ℤ))
        (runB.endAmount fun z w => (slashLost (slashSupport pq split pulled counted) v z w : ℤ)) ≤
      (pinCorrelation pulled fin : ℤ) := by
  classical
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitPulled := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps runA.chainSteps)
  dsimp only at finSplit splitPulled
  set H := slashSupport pq split pulled counted with hH
  set S := (heldCoreSets fin pq).filter fun v => pinCorrelationDue pulled fin v = true
  -- Each weighed member is in a core that a state after the finalized one holds.
  have support : ∀ v ∈ H, ∃ later : BeaconState preset .pq,
      Nonempty (Run config checks ⟨.pq, fin⟩ ⟨.pq, later⟩) ∧ ∃ t : Epoch,
        v ∈ coreSetAt later pq t ∧ v ∈ heldCoreSets later pq ∧
          t.toNat ≤ (getCurrentEpoch fin).toNat + 3 := by
    intro v member
    simp only [hH, slashSupport, Finset.mem_union] at member
    rcases member with (atSplit | atPulled) | (previous | current)
    · obtain ⟨t, inCore, le⟩ := core_of_held atSplit
      exact ⟨split, ⟨fromFin⟩, t, inCore, atSplit, by omega⟩
    · obtain ⟨t, inCore, le⟩ := core_of_held atPulled
      exact ⟨pulled, ⟨fromFin.append runA⟩, t, inCore, atPulled, by omega⟩
    · refine ⟨counted, ⟨fromFin.append runB⟩, _, previous, ?_, ?_⟩
      · simp only [heldCoreSets, Finset.mem_union]
        exact .inl (.inl previous)
      · rw [getPreviousEpoch_toNat]
        omega
    · refine ⟨counted, ⟨fromFin.append runB⟩, _, current, ?_, by omega⟩
      simp only [heldCoreSets, Finset.mem_union]
      exact .inl (.inr current)
  -- On each branch a member's penalty is charged at one end at most, and only for one in `S`.
  have branch : ∀ {last : BeaconState preset .pq}
      (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩),
      (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1 → ∀ v : ValidatorIndex,
      run.endAmount (fun z w => (slashLost H v z w : ℤ)) ≤
        if v ∈ S then (PinTerms.capAt ⟨.pq, fin⟩ v.toNat : ℤ) else 0 := by
    intro last run lastLe v
    have ends : ∀ (z w : ForkedBeaconState preset)
        (computed : advanceSlotAcross config checks z = .ok w),
        run.Contains (Step.slot computed) → getCurrentEpoch z.state < getCurrentEpoch w.state →
        slashLost H v z w ≠ 0 → ∃ a, fin.validators.data[v.toNat]? = some a ∧ v ∈ S ∧
          (getCurrentEpoch z.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 =
            a.withdrawableEpoch.toNat ∧
          slashLost H v z w ≤ PinTerms.capAt ⟨.pq, fin⟩ v.toNat := by
      intro z w computed member crossing nonzero
      obtain ⟨pre, post, -⟩ := Run.contains_split run (Step.slot computed) member
      have zPq : z.fork = .pq := PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps pre.chainSteps)
      obtain ⟨zf, zs⟩ := z
      dsimp only at zPq
      subst zPq
      have wLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
      have zLt := UInt64.lt_iff_toNat_lt.mp crossing
      have zGe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      dsimp only at wLe zLt zGe
      have inside : v ∈ H := by
        by_contra out
        exact nonzero (by simp [slashLost, out])
      have lostEq : slashLost H v ⟨.pq, zs⟩ w = PinBranchDrift.pinSlashDue ⟨.pq, zs⟩ v.toNat := by
        simp [slashLost, inside]
      rw [lostEq] at nonzero ⊢
      obtain ⟨later, ⟨toLater⟩, t, inCore, held, reach⟩ := support v inside
      obtain ⟨a, found, slashed, atFin, due, small⟩ := slashDue_facts pq genesis caps order window
        twoSlots withdrawDelay seed vector history toLater (fromFin.append pre) positive (by omega)
        inCore held reach nonzero
      refine ⟨a, found, Finset.mem_filter.mpr ⟨atFin, ?_⟩, due, small⟩
      simp only [pinCorrelationDue, found, Option.any_some, slashed, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
    by_cases inS : v ∈ S
    · rw [ite_eq_left inS]
      obtain ⟨a, found⟩ : ∃ a, fin.validators.data[v.toNat]? = some a := by
        have flag := (Finset.mem_filter.mp inS).2
        cases found : fin.validators.data[v.toNat]? with
        | none => simp [pinCorrelationDue, found] at flag
        | some a => exact ⟨a, rfl⟩
      refine (endAmount_once_le run (slashLost H v)
        (a.withdrawableEpoch.toNat - preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2)
        (PinTerms.capAt ⟨.pq, fin⟩ v.toNat) fun z w computed member crossing nonzero => ?_).trans ?_
      · obtain ⟨b, found', -, due, small⟩ := ends z w computed member crossing nonzero
        obtain rfl := Option.some.inj (found.symm.trans found')
        exact ⟨by omega, small⟩
      · split <;> omega
    · rw [ite_eq_right inS]
      refine (endAmount_once_le run (slashLost H v) 0 0
        fun z w computed member crossing nonzero => ?_).trans ?_
      · obtain ⟨_, _, member', _⟩ := ends z w computed member crossing nonzero
        exact absurd member' inS
      · split <;> simp
  have total : pinCorrelation pulled fin = ∑ v ∈ S, PinTerms.capAt ⟨.pq, fin⟩ v.toNat := by
    unfold pinCorrelation
    exact dite_eq_left pq
  have inside : U.filter (· ∈ S) ⊆ S := fun v member => (Finset.mem_filter.mp member).2
  have subset := Finset.sum_le_sum_of_subset
    (f := fun v : ValidatorIndex => PinTerms.capAt ⟨.pq, fin⟩ v.toNat) inside
  refine (Finset.sum_le_sum fun v _ =>
    max_le (branch runA (by omega) v) (branch runB near v)).trans ?_
  rw [← Finset.sum_filter, total]
  exact_mod_cast subset

end PinSlashCharge

/-! ## A run without a slashed core member needs no charge -/

section Execution

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Without `PinCoreSlashed`, no core member near a state that an honest store reads is slashed. -/
theorem unslashed_of_not_coreSlashed {g : ForkedBeaconState preset} {last : ℕ}
    (none : ¬ PinCoreSlashed (e := e) g last) (pq : .pq ≤ fork)
    {split state : BeaconState preset fork}
    (toSplit : Nonempty (Run config checks g ⟨fork, split⟩))
    (toState : Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, state⟩))
    (recent : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch split).toNat + 3)
    (read : ∃ w ∈ J, ∃ k, (e.world k).time ≤ last ∧
      ((∃ head, ((e.world k).state w).getPulledUpHeadState config head = .ok state) ∨
        ∃ (root : Root) (base : BeaconState preset fork),
          ((e.world k).state w).blockStates[root]? = some base ∧
          (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state))) :
    ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets state pq,
      (slashedFlagAt state v.toNat).getD false = false := by
  intro v member
  by_contra flagged
  exact none ⟨pq, split, state, v, toSplit, toState, recent, read, member, by simpa using flagged⟩

/-- Without a slashed core member at the end of either branch, the slack is zero. -/
theorem pinSlashSlack_eq_zero {pq : .pq ≤ fork} {split pulled counted : BeaconState preset fork}
    (cleanA : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) :
    pinSlashSlack pq split pulled counted = 0 := by
  have empty : ∀ {state : BeaconState preset fork},
      (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets state pq,
        (slashedFlagAt state v.toNat).getD false = false) → pinNewlySlashed pq split state = ∅ := by
    intro state clean
    refine Finset.eq_empty_of_forall_notMem fun v member => ?_
    obtain ⟨held, -, flag⟩ := Finset.mem_filter.mp member
    rw [clean v held] at flag
    exact Bool.false_ne_true flag
  simp [pinSlashSlack, empty cleanA, empty cleanB]

/-- **Without a slashed core member, the pin at margin `0` charges nothing for slashings.**

`PinSlashOver` never holds for an honest caller.

The reserve term `pinCorrelation` is zero for a pulled-up head that an honest store reads by `last`.

The finalized state has to be on the run to that head, at depth 4 or less.

`Execution.callObligations_of_uncharged` gives the step for the obligations of a call. -/
theorem slashCharge_of_unslashed {g : ForkedBeaconState preset} {last : ℕ}
    (none : ¬ PinCoreSlashed (e := e) g last) :
    (∀ u ∈ J, ∀ events index, ¬ PinSlashOver (e := e) g last 0 u events index) ∧
      ∀ (_ : .pq ≤ fork), ∀ u ∈ J, ∀ n (head : Root) (pulled fin : BeaconState preset fork),
        (e.world n).time ≤ last →
        ((e.world n).state u).getPulledUpHeadState config head = .ok pulled →
        Nonempty (Run config checks g ⟨fork, fin⟩) →
        Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, pulled⟩) →
        pinDepth pulled fin ≤ 4 → pinCorrelation pulled fin = 0 := by
  refine ⟨?_, ?_⟩
  · rintro u caller events index ⟨j, -, n, -, pq, node, pulled, anc, fin, counted, base, target,
      time, -, pulledOk, -, -, -, -, shallow, ⟨w, receiver, k, root, timeK, held, shape⟩, -, near,
      ⟨toFin⟩, ⟨split, parts⟩, everywhere⟩
    have over := everywhere split parts
    obtain ⟨-, ⟨fromFin⟩, toPulled, toCounted⟩ := parts
    have reach : counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted :=
      shape.imp id fun ⟨slot, _, _, _, _, _, ok⟩ => ⟨slot, ok⟩
    have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
    dsimp only at finSplit
    unfold pinDepth at shallow
    rw [pinSlashSlack_eq_zero
      (unslashed_of_not_coreSlashed none pq ⟨toFin.append fromFin⟩ toPulled (by omega)
        ⟨u, caller, n, time, .inl ⟨node.root, pulledOk⟩⟩)
      (unslashed_of_not_coreSlashed none pq ⟨toFin.append fromFin⟩ toCounted (by omega)
        ⟨w, receiver, k, timeK, .inr ⟨root, base, held, reach⟩⟩)] at over
    omega
  · intro pq u caller n head pulled fin time pulledOk toFin ⟨run⟩ shallow
    unfold pinDepth at shallow
    have clean := unslashed_of_not_coreSlashed none pq toFin ⟨run⟩ (by omega)
      ⟨u, caller, n, time, .inl ⟨head, pulledOk⟩⟩
    unfold pinCorrelation
    rw [dite_eq_left pq]
    refine Finset.sum_eq_zero fun v member => ?_
    -- A slashed member at the finalized state is still slashed at the call.
    exfalso
    obtain ⟨held, due⟩ := Finset.mem_filter.mp member
    unfold pinCorrelationDue at due
    cases found : fin.validators.data[v.toNat]? with
    | none => simp [found] at due
    | some a =>
      simp only [found, Option.any_some, Bool.and_eq_true] at due
      obtain ⟨b, foundP, flagP⟩ := run.slashedPersistence v.toNat a found due.1
      have foundP : pulled.validators.data[v.toNat]? = some b := foundP
      have flat := clean v (Finset.mem_union_left _ held)
      simp [slashedFlagAt, foundP, flagP] at flat

end Execution

end EthLib.Consensus.Models.Network
