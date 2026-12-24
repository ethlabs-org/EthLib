module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveShared
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveActive
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveOrbit
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveActivation
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
import EthLib.Consensus.Proofs.Transition.RetiredValidator
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.BlockCreditBound
import Batteries.Data.UInt
-- The private read of the effective balance that a slot step writes.
import all EthLib.Consensus.Proofs.StakeFall.RunPath

/-!
# The shared credits of a window, added up

`shared_total` bounds the shared credits of any validators that are no source of a landing.

A slashing pays a share of the slashed validator's effective balance.

That balance can rise by the same credits, so the bound on the slashing rewards closes on itself.

`toll_total` bounds how many validators a shared credit can reach.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The amounts of two runs in sequence add up. -/
theorem runSum_append (f : {x y : ForkedBeaconState preset} → Step config checks x y → ℕ)
    {x m y : ForkedBeaconState preset} (one : Run config checks x m)
    (two : Run config checks m y) : runSum f (one.append two) = runSum f one + runSum f two := by
  induction two with
  | nil => rfl
  | snoc pre step ih =>
    change runSum f (one.append pre) + f step = _
    simp only [runSum]
    rw [ih, Nat.add_assoc]

/-- An amount that is at most another in each step has at most its sum. -/
theorem runSum_le (f h : {x y : ForkedBeaconState preset} → Step config checks x y → ℕ)
    {x : ForkedBeaconState preset}
    (each : ∀ {m z : ForkedBeaconState preset}, Run config checks x m →
      ∀ step : Step config checks m z, f step ≤ h step)
    {y : ForkedBeaconState preset} (run : Run config checks x y) : runSum f run ≤ runSum h run := by
  induction run with
  | nil => exact Nat.le_refl _
  | snoc pre step ih => exact Nat.add_le_add ih (each pre step)

/-- A sum over a set whose members a list names is at most the sum over the list. -/
theorem sum_le_list {α : Type} (S : Finset ℕ) (f : ℕ → ℕ) (name : α → ℕ) (l : List α)
    (named : ∀ i ∈ S, ∃ a ∈ l, name a = i) : ∑ i ∈ S, f i ≤ (l.map fun a => f (name a)).sum := by
  classical
  induction l generalizing S with
  | nil =>
    rw [Finset.sum_eq_zero fun i member => by
      obtain ⟨_, inside, -⟩ := named i member
      cases inside]
    exact Nat.zero_le _
  | cons a rest ih =>
    have less := ih (S.erase (name a)) fun i member => by
      obtain ⟨apart, inside⟩ := Finset.mem_erase.mp member
      obtain ⟨b, listed, same⟩ := named i inside
      rcases List.mem_cons.mp listed with rfl | later
      · exact absurd same.symm apart
      · exact ⟨b, later, same⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases member : name a ∈ S
    · rw [← Finset.add_sum_erase _ _ member]
      omega
    · rw [Finset.erase_eq_of_notMem member] at less
      omega

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- **An effective balance rises above its start only by credits.** -/
theorem effective_le_reached {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) {i : ℕ} (inside : i < fin.validators.data.size) :
    effectiveAt y i ≤ pinReachedBalance fin i + runSum (stepGain i) run +
        runSum (stepShared i) run ∧
      min (actualBalanceAt y i) (capAt ⟨.pq, fin⟩ i) ≤
        min (actualBalanceAt ⟨.pq, fin⟩ i) (capAt ⟨.pq, fin⟩ i) + runSum (stepGain i) run +
          runSum (stepShared i) run := by
  have base : max (effectiveAt ⟨.pq, fin⟩ i) (min (actualBalanceAt ⟨.pq, fin⟩ i)
      (capAt ⟨.pq, fin⟩ i)) = pinReachedBalance fin i := rfl
  induction run with
  | nil =>
    simp only [runSum]
    omega
  | @snoc m z pre step ih =>
    obtain ⟨effective, balance⟩ := ih
    have pqM := Setup.pq pre
    have insideM := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    have rise := step_rise i step pqM
    have capZ := (pre.snoc step).capAt_eq_of_izar (show Fork.izar ≤ Fork.pq by decide) inside
    simp only [runSum]
    have kept : effectiveAt z i ≤ max (effectiveAt m i)
        (min (actualBalanceAt z i) (capAt ⟨.pq, fin⟩ i)) := by
      cases step with
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        have same := effectiveKept_processBlock blockRun.processedOk i insideM
        exact (le_of_eq same).trans (Nat.le_max_left _ _)
      | slot ok =>
        rcases slot_update pqM ok insideM with same | ⟨bal, e, c, r, balEq, eEq, cEq, rEq, scalar⟩
        · exact (le_of_eq same).trans (Nat.le_max_left _ _)
        rcases updatedEffectiveBalance_split scalar with ⟨kept, -, -⟩ | ⟨moved, -⟩
        · rw [rEq, eEq, kept]
          exact Nat.le_max_left _ _
        · rw [rEq, balEq, ← capZ, cEq, moved, UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
          omega
    constructor <;> omega

/-! ## The slashed validators -/

/-- The slashed validators of a run are few, and `fin` holds them all. -/
theorem newlySlashed_facts (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y)
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch fin).toNat + 3) :
    (∀ i ∈ newlySlashed ⟨.pq, fin⟩ y, i < fin.validators.data.size) ∧
      (newlySlashed ⟨.pq, fin⟩ y).card ≤ run.blockCount *
        (preset.MAX_PROPOSER_SLASHINGS.toNat +
          preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2) := by
  classical
  have mem : ∀ (x z : ForkedBeaconState preset) i, i ∈ newlySlashed x z ↔
      (slashedFlagAt x.state i).getD false = false ∧
        (slashedFlagAt z.state i).getD false = true := by
    intro x z i
    simp only [newlySlashed, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', slashedFlagAt]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra outside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at h
    simp at h
  induction run with
  | nil =>
    have none : newlySlashed (⟨.pq, fin⟩ : ForkedBeaconState preset) ⟨.pq, fin⟩ = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i member => ?_
      obtain ⟨clean, flag⟩ := (mem _ _ i).mp member
      rw [clean] at flag
      cases flag
    rw [none]
    simp
  | @snoc m z pre step ih =>
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    obtain ⟨inside, few⟩ := ih (by omega)
    have cover : newlySlashed ⟨.pq, fin⟩ z ⊆ newlySlashed ⟨.pq, fin⟩ m ∪ newlySlashed m z := by
      intro i member
      obtain ⟨clean, flag⟩ := (mem _ _ i).mp member
      rw [Finset.mem_union, mem, mem]
      cases middle : (slashedFlagAt m.state i).getD false with
      | true => exact .inl ⟨clean, rfl⟩
      | false => exact .inr ⟨rfl, flag⟩
    have size := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    cases step with
    | slot ok =>
      have none : newlySlashed m z = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i member => ?_
        obtain ⟨clean, flag⟩ := (mem _ _ i).mp member
        rw [slashedFlagAt_advanceSlotAcross ok i, clean] at flag
        cases flag
      rw [none, Finset.union_empty] at cover
      rw [none, Finset.card_empty] at size
      exact ⟨fun i member => inside i (cover member), size.trans (by simpa [Run.blockCount])⟩
    | @block f s t engine signed due ok =>
      have pqF : .pq ≤ f := Setup.pq pre
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have processed := blockRun.processedOk
      have named : ∀ i ∈ newlySlashed (⟨f, s⟩ : ForkedBeaconState preset) ⟨f, blockRun.result⟩,
          (∃ old, s.validators.data[i]? = some old ∧
            BlockLedger.Eligible (getCurrentEpoch s) old) ∧
          ∃ v ∈ signed.message.body.proposerSlashings.data.toList.map
              (·.signedHeader1.message.proposerIndex) ++
            signed.message.body.attesterSlashings.data.toList.flatMap slashingIndices,
              v.toNat = i := fun i member => by
        obtain ⟨clean, flag⟩ := (mem _ _ i).mp member
        exact block_newly_slashed (Nat.le_trans (by decide) pqF) processed flag clean
      constructor
      · intro i member
        rcases Finset.mem_union.mp (cover member) with old | new
        · exact inside i old
        -- A validator that joins after `fin` is not yet active in the window.
        obtain ⟨old, found, -, began, -⟩ := (named i new).1
        by_contra outside
        have seed := setup.seed
        have top := PinBranchDrift.epoch_twice_lt setup.twoSlots fin
        have beganNat := UInt64.le_iff_toNat_le.mp began
        have sEpoch : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch fin).toNat + 3 :=
          mz.trans short
        have late := joins_after setup.genesis history pre (Nat.le_refl _)
          setup.window.seedRoom (E := (getCurrentEpoch fin).toNat + 3)
          (by dsimp only; omega) (by
            have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
            omega) i old (Nat.le_of_not_lt outside) found
        omega
      · have length := block_slashed_length pqF processed
        have block : (newlySlashed (⟨f, s⟩ : ForkedBeaconState preset)
            ⟨f, blockRun.result⟩).card ≤ preset.MAX_PROPOSER_SLASHINGS.toNat +
              preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2 := by
          refine (Finset.card_le_card (t := ((signed.message.body.proposerSlashings.data.toList.map
              (·.signedHeader1.message.proposerIndex) ++
            signed.message.body.attesterSlashings.data.toList.flatMap slashingIndices).map
              UInt64.toNat).toFinset) fun i member => ?_).trans <|
            (List.toFinset_card_le _).trans (by rw [List.length_map]; exact length)
          obtain ⟨v, listed, same⟩ := (named i member).2
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, listed, same⟩)
        refine size.trans ?_
        simp only [Run.blockCount, Nat.succ_mul]
        omega

/-- **No newly slashed validator could withdraw during the run.**

A slashing needs a validator that can't withdraw yet, and it then delays the withdrawal. -/
theorem newlySlashed_unwithdrawn (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y)
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch fin).toNat + 3) :
    Unwithdrawn fin (newlySlashed ⟨.pq, fin⟩ y) config checks y := by
  intro i member m pre rest v found
  have inside := (newlySlashed_facts setup run short).1 i member
  have flags := (Finset.mem_filter.mp member).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
  obtain ⟨clean, flag⟩ := flags
  have delay := setup.delay
  have vector := setup.vector
  have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have my := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  dsimp only at fm
  have start := Array.getElem?_eq_getElem inside
  have cleanStart : fin.validators.data[i].slashed = false := by simpa [start] using clean
  cases slashed : v.slashed with
  | true =>
    have far := (pre.newly_slashed_withdrawableEpoch_of_caps setup.caps (by omega) i _ v start
      found cleanStart slashed).2
    dsimp only at far
    omega
  | false =>
    by_contra reached
    have order := UInt64.le_iff_toNat_le.mp
      (((history.append pre).invariant setup.genesis.invariant).exitsOrdered v
        (Array.mem_of_getElem? found))
    cases read : y.state.validators.data[i]? with
    | none => simp [read] at flag
    | some w =>
      have stays := (rest.retired_validator setup.caps (fun _ => by omega) i v w found read
        (UInt64.le_iff_toNat_le.mpr (by omega)) slashed (UInt64.le_iff_toNat_le.mpr
          (by omega))).1
      simp [read, stays] at flag

/-- The slashing rewards of a run, over any validators, are within its slashing events. -/
private theorem whistle_le_events (P : Finset ℕ) {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (run : Run config checks x y) (high : ℕ) (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events) :
    ∑ i ∈ P, runSum (stepWhistle i) run ≤
      (events.map fun e => if e.source = .slashings then e.creditLimit else 0).sum := by
  induction run generalizing events with
  | nil => simp [runSum]
  | @snoc m z pre step ih =>
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, last⟩ := replayed
    rw [ite_eq_left (by omega)] at last
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    have before := ih (by omega) priorOk
    simp only [runSum, Finset.sum_add_distrib, List.map_append, List.sum_append]
    refine Nat.add_le_add before ?_
    have same : stepEvents step = added := by simp [stepEvents, addedOk]
    have replayed : (Run.nil.snoc step).balanceEvents (getCurrentEpoch m.state).toNat =
        .ok added := by
      simp [Run.balanceEvents, addedOk, bind, Except.bind, pure, Except.pure]
    obtain ⟨found, foundOk, bounded⟩ := (history.append pre).balanceEvents_bounded
      (Run.nil.snoc step) genesis (getCurrentEpoch m.state).toNat
    rw [replayed, Except.ok.injEq] at foundOk
    subst foundOk
    cases step with
    | slot => simp [stepWhistle]
    | block engine signed due ok =>
      simp only [stepWhistle, same]
      clear same replayed addedOk
      induction added with
      | nil => simp [credits]
      | cons e rest ih =>
        have ih := ih fun e member => bounded e (.tail _ member)
        have one := (sum_creditAt_le_credits P e).trans (bounded e (.head _)).1
        simp only [credits, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
        by_cases source : e.source = .slashings
        · simp only [source, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
            Finset.sum_add_distrib]
          exact Nat.add_le_add one ih
        · simp only [source, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih

/-- **The slashing rewards of a run are a share of what each slashed validator could reach.**

`reach` bounds the effective balance of such a validator at each state of the run. -/
theorem whistle_le (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) (P : Finset ℕ) (reach : ℕ → ℕ)
    (reached : ∀ i ∈ newlySlashed ⟨.pq, fin⟩ y, ∀ {m : ForkedBeaconState preset}
      (pre : Run config checks ⟨.pq, fin⟩ m) (rest : Run config checks m y),
      run = pre.append rest → effectiveAt m i ≤ reach i) :
    ∑ i ∈ P, runSum (stepWhistle i) run ≤ (∑ i ∈ newlySlashed ⟨.pq, fin⟩ y, reach i) /
      (parameters preset .pq).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
  obtain ⟨events, replayed, -⟩ :=
    history.balanceEvents_bounded run setup.genesis (getCurrentEpoch y.state).toNat
  refine (whistle_le_events P setup.genesis history run _ (Nat.le_succ _) replayed).trans ?_
  have credits := slashing_credits_le_any history run setup.genesis _ (Nat.le_succ _)
    (newlySlashed ⟨.pq, fin⟩ y)
    (fun i => reach i / (parameters preset .pq).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)
    (fun {a b} step member i inside marks => by
      obtain ⟨pre, post, split⟩ := run.contains_split step member
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at marks
      have flags := fun {x z : ForkedBeaconState preset} (part : Run config checks x z) =>
        part.slashedPersistence
      have listed : i ∈ newlySlashed (⟨.pq, fin⟩ : ForkedBeaconState preset) y := by
        have late : (y.state.validators.data[i]?.map (·.slashed)).getD false = true := by
          cases found : b.state.validators.data[i]? with
          | none => simp [found] at marks
          | some v =>
            obtain ⟨w, read, flag⟩ := flags post i v found (by simpa [found] using marks.2)
            simp [read, flag]
        have early : (fin.validators.data[i]?.map (·.slashed)).getD false = false := by
          cases found : fin.validators.data[i]? with
          | none => simp
          | some v =>
            cases flag : v.slashed with
            | false => simp [flag]
            | true =>
              obtain ⟨w, read, marked⟩ := flags pre i v found flag
              simp [read, marked] at marks
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by simp [early, late]⟩
        by_contra outside
        simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at late
      refine ⟨listed, ?_⟩
      have fork : a.fork = .pq := fork_eq_pq_of_le (Setup.pq pre)
      rw [fork]
      refine Nat.div_le_div_right (reached i listed pre ((Run.nil.snoc step).append post) ?_)
      rw [split, Run.append_assoc]
      rfl) replayed
  refine credits.trans ?_
  -- A sum of quotients is at most the quotient of the sum.
  generalize (parameters preset .pq).WHISTLEBLOWER_REWARD_QUOTIENT.toNat = q
  rcases Nat.eq_zero_or_pos q with rfl | positive
  · simp
  · refine (Nat.le_div_iff_mul_le positive).mpr ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _

end EthLib.Consensus.PinMove
