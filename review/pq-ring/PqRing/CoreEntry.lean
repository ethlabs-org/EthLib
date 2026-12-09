import PqRing.Membership
import PqRing.EnterCoreControl

/-!
# The ring's core entry rows (lane E, #13 r576)

How `computeCore` moves the core from one epoch to the next, against `PqRing.Model` and pq-cl
`investigations/uniform-dynasties/orbit-structure.md` at [a28d10b].

- **Core monotone in candidacy** (:173–191, :210–211): the new core is the previous core less
  non-candidates, plus entrants, less displaced members. A member is displaced only when the core
  is full, it ranks lowest (smallest effective balance, highest index on a tie), and the entrant's
  effective balance is strictly larger. Kernel control: `PqRing.EnterCoreControl`.
- **No exiting entrant** (:61, :149–160): every validator that enters the core has
  `exit_epoch = FAR_FUTURE_EPOCH`. Kernel control: `CoreEntryControl` below.

[a28d10b]: https://github.com/ethlabs-org/pq-cl/blob/a28d10b/investigations/uniform-dynasties/orbit-structure.md
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {rc : RingConfig}

/-- The previous core's members that are still candidates, each once: where `computeCore`
starts. -/
def keptCore (s : RingState preset) (before : Epoch) (candidates : List ValidatorIndex) :
    List ValidatorIndex :=
  ((s.setAt before).core.filter (candidates.contains ·)).dedup

/-! ## The lowest-ranked core member -/

/-- `ranksBelow` is transitive: effective balance first, then the higher index lower. -/
private theorem ranksBelow_trans {s : RingState preset} {a b c : ValidatorIndex}
    (one : ranksBelow s a b = true) (two : ranksBelow s b c = true) : ranksBelow s a c = true := by
  simp only [ranksBelow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt] at *
  have ab := @UInt64.toNat_inj (effectiveBalanceOf s a) (effectiveBalanceOf s b)
  have bc := @UInt64.toNat_inj (effectiveBalanceOf s b) (effectiveBalanceOf s c)
  have ac := @UInt64.toNat_inj (effectiveBalanceOf s a) (effectiveBalanceOf s c)
  rcases one with one | ⟨eq1, lt1⟩ <;> rcases two with two | ⟨eq2, lt2⟩
  · exact .inl (by omega)
  · exact .inl (by rw [← bc.mpr eq2]; exact one)
  · exact .inl (by rw [ab.mpr eq1]; exact two)
  · exact .inr ⟨eq1.trans eq2, by omega⟩

/-- The smallest core validator ranks lowest: no core member ranks below it. -/
private theorem getSmallestCoreValidatorIndex_least {s : RingState preset}
    {core : List ValidatorIndex} {x : ValidatorIndex}
    (computed : getSmallestCoreValidatorIndex s core = .ok x) :
    ∀ y ∈ core, ranksBelow s y x = false := by
  match core, computed with
  | first :: rest, computed =>
    simp only [getSmallestCoreValidatorIndex, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    -- The fold keeps the best so far below none of the members seen.
    have irrefl : ∀ a, ranksBelow s a a = false := fun a => by simp [ranksBelow]
    have keep : ∀ (l : List ValidatorIndex) (best : ValidatorIndex) (seen : List ValidatorIndex),
        (∀ y ∈ seen, ranksBelow s y best = false) →
        ∀ y ∈ seen ++ l,
          ranksBelow s y (l.foldl (fun best i => if ranksBelow s i best then i else best) best) =
            false := by
      intro l
      induction l with
      | nil => intro best seen least y member; simpa using least y (by simpa using member)
      | cons i l ih =>
        intro best seen least y member
        simp only [List.foldl_cons]
        refine ih _ (seen ++ [i]) (fun z zMem => ?_) y (by simpa using member)
        rcases List.mem_append.mp zMem with old | new
        · split
          · rename_i below
            cases h : ranksBelow s z i
            · rfl
            · exact absurd (ranksBelow_trans h below) (by simp [least z old])
          · exact least z old
        · rcases List.mem_singleton.mp new with rfl
          split
          · exact irrefl z
          · rename_i notBelow
            simpa using notBelow
    exact keep rest first [first] (fun y member => by
      rcases List.mem_singleton.mp member with rfl
      exact irrefl y)

/-- **K1, one admission.** An admitted entrant takes a free seat, or, when the core is full,
displaces the core member that ranks lowest, whose effective balance is strictly smaller. -/
theorem enterCore_displaces {s : RingState preset} {core core' : List ValidatorIndex}
    {index : ValidatorIndex}
    (admitted : canEnterCore config s core index = .ok true)
    (computed : enterCore config s core index = .ok core') :
    (core.length < config.MAX_ACTIVE_VALIDATORS.toNat ∧ core' = core.insert index) ∨
      (config.MAX_ACTIVE_VALIDATORS.toNat ≤ core.length ∧
        ∃ x ∈ core, core' = (core.erase x).insert index ∧
          effectiveBalanceOf s x < effectiveBalanceOf s index ∧
          ∀ y ∈ core, ranksBelow s y x = false) := by
  simp only [enterCore, bind, Except.bind] at computed
  split at computed
  · rename_i full
    split at computed
    · cases computed
    rename_i x xOk
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    -- With the core full, `canEnterCore` compared the entrant with this same smallest member.
    have notFree : ¬ core.length < config.MAX_ACTIVE_VALIDATORS.toNat := Nat.not_lt.mpr full
    simp only [canEnterCore, notFree, ↓reduceIte, bind, Except.bind, xOk, pure, Except.pure,
      Except.ok.injEq, decide_eq_true_eq] at admitted
    exact .inr ⟨full, x, getSmallestCoreValidatorIndex_mem xOk, computed.symm, admitted,
      getSmallestCoreValidatorIndex_least xOk⟩
  · rename_i free
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inl ⟨Nat.lt_of_not_le free, computed.symm⟩

/-- Along the admissions of the loop, each member of the final core was in the starting core or
was admitted, and a starting member that leaves was displaced by an admitted entrant with strictly
more effective balance. -/
private theorem AdmitChain.members {s : RingState preset}
    {core entered core' : List ValidatorIndex}
    (chain : AdmitChain config s core entered core') :
    (∀ i ∈ core', i ∈ core ∨ i ∈ entered) ∧
      ∀ i ∈ core, i ∉ core' → ∃ j ∈ entered, effectiveBalanceOf s i < effectiveBalanceOf s j := by
  induction chain with
  | nil => exact ⟨fun i member => .inl member, fun i member out => absurd member out⟩
  | @cons core next core' index entered admitted added rest ih =>
    obtain ⟨from_, displaced⟩ := ih
    -- The step: a free seat, or the lowest-ranked member swapped out.
    have step : (∀ i ∈ next, i ∈ core ∨ i = index) ∧
        ∀ i ∈ core, i ∉ next → effectiveBalanceOf s i < effectiveBalanceOf s index := by
      rcases enterCore_displaces admitted added with ⟨-, rfl⟩ | ⟨-, x, -, rfl, lower, -⟩
      · refine ⟨fun i member => ?_, fun i member out => absurd (List.mem_insert_of_mem member) out⟩
        rcases List.mem_insert_iff.mp member with rfl | old
        · exact .inr rfl
        · exact .inl old
      · refine ⟨fun i member => ?_, fun i member out => ?_⟩
        · rcases List.mem_insert_iff.mp member with rfl | old
          · exact .inr rfl
          · exact .inl (List.mem_of_mem_erase old)
        · by_cases same : i = x
          · subst same
            exact lower
          · exact absurd (List.mem_insert_of_mem ((List.mem_erase_of_ne same).mpr member)) out
    refine ⟨fun i member => ?_, fun i member out => ?_⟩
    · rcases from_ i member with mid | later
      · rcases step.1 i mid with old | rfl
        · exact .inl old
        · exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ later)
    · by_cases mid : i ∈ next
      · obtain ⟨j, jMem, lt⟩ := displaced i mid out
        exact ⟨j, List.mem_cons_of_mem _ jMem, lt⟩
      · exact ⟨index, List.mem_cons_self .., step.2 i member mid⟩

/-- **K2, the entry loop.** Each member of the returned core was in the core or is an entrant,
and a core member that leaves was outranked: some entrant has strictly more effective
balance. -/
theorem admitEntrants_members {s : RingState preset}
    {core entrants core' : List ValidatorIndex} {budget : Gwei} {waiting : Option Gwei}
    (computed : admitEntrants config s core entrants budget = .ok (core', waiting)) :
    (∀ i ∈ core', i ∈ core ∨ i ∈ entrants) ∧
      ∀ i ∈ core, i ∉ core' →
        ∃ j ∈ entrants, effectiveBalanceOf s i < effectiveBalanceOf s j := by
  obtain ⟨entered, rest, rfl, chain, -⟩ := admitEntrants_spent computed
  obtain ⟨from_, displaced⟩ := chain.members
  refine ⟨fun i member => ?_, fun i member out => ?_⟩
  · rcases from_ i member with old | new
    · exact .inl old
    · exact .inr (List.mem_append_left _ new)
  · obtain ⟨j, jMem, lt⟩ := displaced i member out
    exact ⟨j, List.mem_append_left _ jMem, lt⟩

/-- **K3, core monotone in candidacy.** The new core holds the previous core's members that are
still candidates, less those displaced, plus entrants. A previous member that is still a candidate
and leaves was outranked by an entrant with strictly more effective balance. -/
theorem computeCore_members {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : computeCore config s epoch candidates = .ok (s', core)) :
    ∃ before, subChecked epoch 1 = .ok before ∧
      (∀ i ∈ core, i ∈ keptCore s before candidates ∨
        i ∈ getCoreEntrants s (keptCore s before candidates) candidates) ∧
      ∀ i ∈ (s.setAt before).core, i ∈ candidates → i ∉ core →
        ∃ j ∈ getCoreEntrants s (keptCore s before candidates) candidates,
          effectiveBalanceOf s i < effectiveBalanceOf s j := by
  obtain ⟨-, -, before, budget, admitted, waiting, subOk, -, admittedOk, -, rfl⟩ :=
    computeCore_coreEntryBalance computed
  obtain ⟨from_, displaced⟩ := admitEntrants_members admittedOk
  refine ⟨before, subOk, fun i member => from_ i ((List.mergeSort_perm _ _).mem_iff.mp member),
    fun i member candidate out => displaced i ?_ fun inAdmitted =>
      out ((List.mergeSort_perm _ _).mem_iff.mpr inAdmitted)⟩
  -- A previous member that is still a candidate is kept at the start.
  exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨member, by simpa using candidate⟩)

/-- **N1, no exiting entrant.** Every member of the new core that was not in the previous core
has no exit epoch. -/
theorem computeCore_entrant_notExiting {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : computeCore config s epoch candidates = .ok (s', core)) :
    ∃ before, subChecked epoch 1 = .ok before ∧
      ∀ i ∈ core, i ∉ (s.setAt before).core → exitEpochOf s i = FAR_FUTURE_EPOCH := by
  obtain ⟨before, subOk, from_, -⟩ := computeCore_members computed
  refine ⟨before, subOk, fun i member outside => ?_⟩
  rcases from_ i member with kept | entrant
  · -- A kept member was in the previous core.
    unfold keptCore at kept
    exact absurd (List.mem_filter.mp (List.mem_dedup.mp kept)).1 outside
  · -- An entrant passed the filter of `getCoreEntrants`, which skips exiting validators.
    unfold getCoreEntrants at entrant
    have passed := (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp entrant)).2
    simp only [Bool.and_eq_true, beq_iff_eq] at passed
    exact passed.2

/-- **N2, no exiting entrant, per update.** Every member of the core written for the update
epoch that was not in the core of the epoch before has no exit epoch. -/
theorem processAttestingSetUpdate_entrant_notExiting {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch before, updateEpoch s epoch ∧ subChecked epoch 1 = .ok before ∧
      ∀ i ∈ (t.setAt epoch).core, i ∉ (s.setAt before).core →
        exitEpochOf s i = FAR_FUTURE_EPOCH := by
  obtain ⟨epoch, s', core, orbit, count, upd, coreOk, -, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  obtain ⟨before, subOk, notExiting⟩ := computeCore_entrant_notExiting coreOk
  refine ⟨epoch, before, upd, subOk, ?_⟩
  rw [setAt_withSet]
  exact notExiting

end EthLib.Consensus.Ring

/-! ## Control: an exiting validator does not enter the core

Kernel-checked, on the state of `PqRing.EnterCoreControl`: a minimal PQ state with validators 0
and 1 in the core (32 and 2048 ETH) and validator 2 (64 ETH) as the would-be entrant. With
validator 2 exiting at epoch 20, `getCoreEntrants` skips it; with no exit it is the one entrant.
This is the filter N1 reads (sketch :149–160). -/

namespace EthLib.Consensus.Ring.CoreEntryControl

open Base EnterCoreControl

/-- `s0` with validator 2 exiting at epoch 20. -/
def exitingState : BeaconState Preset.minimal .pq :=
  { s0 with validators := .ofData #[validatorWith 7 32000000000, validatorWith 8 2048000000000,
      { validatorWith 9 64000000000 with exitEpoch := 20 }] (fun h => absurd h (by decide)) }

/-- The ring over `exitingState`. -/
def exitingRing : RingState Preset.minimal := initialRingState exitingState

/-- With validator 2 exiting, no candidate outside the core `[0, 1]` is an entrant. -/
theorem getCoreEntrants_skips_exiting : getCoreEntrants exitingRing [0, 1] [0, 1, 2] = [] := by
  decide +kernel

/-- With validator 2 not exiting, it is the one entrant. -/
theorem getCoreEntrants_takes_live : getCoreEntrants ring [0, 1] [0, 1, 2] = [2] := by
  decide +kernel

end EthLib.Consensus.Ring.CoreEntryControl
