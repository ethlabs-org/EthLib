import PqRing.Membership

/-!
# The ring's core entry rows (lane E, #13 r576)

How `updateCore` moves the core from one epoch to the next, against `PqRing.Model` (spec
1dd41bfa6) and pq-cl `investigations/uniform-dynasties/orbit-structure.md` at [a28d10b]. The
previous core is the one `getAttestingSet` returns for the epoch before: the empty set before the
fork, otherwise the ring slot, which must hold that epoch.

- **Core monotone in candidacy** (:173–191, :210–211): the new core is the previous core less
  non-candidates, plus entrants, less displaced members. A member is displaced only when the core
  is full, it ranks lowest (smallest effective balance, highest index on a tie), and the entrant's
  effective balance is strictly larger. Kernel control: `PqRing.EnterCoreControl`.
- **No exiting entrant** (:61, :149–160): every validator that enters the core has
  `exit_epoch = FAR_FUTURE_EPOCH`. Kernel control: `PqRing.CoreEntryControl`.

[a28d10b]: https://github.com/ethlabs-org/pq-cl/blob/a28d10b/investigations/uniform-dynasties/orbit-structure.md
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {rc : RingConfig}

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
private theorem getLowestBalanceCoreValidator_least {s : RingState preset}
    {core : List ValidatorIndex} {x : ValidatorIndex}
    (computed : getLowestBalanceCoreValidator s core = .ok x) :
    ∀ y ∈ core, ranksBelow s y x = false := by
  match core, computed with
  | first :: rest, computed =>
    simp only [getLowestBalanceCoreValidator, pure, Except.pure, Except.ok.injEq] at computed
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
    (admitted : canEnterCore rc s core index = .ok true)
    (computed : enterCore rc s core index = .ok core') :
    (core.length < rc.CORE_SIZE.toNat ∧ core' = core.insert index) ∨
      (rc.CORE_SIZE.toNat ≤ core.length ∧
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
    have notFree : ¬ core.length < rc.CORE_SIZE.toNat := Nat.not_lt.mpr full
    simp only [canEnterCore, notFree, ↓reduceIte, bind, Except.bind, xOk, pure, Except.pure,
      Except.ok.injEq, decide_eq_true_eq] at admitted
    exact .inr ⟨full, x, getLowestBalanceCoreValidator_mem xOk, computed.symm, admitted,
      getLowestBalanceCoreValidator_least xOk⟩
  · rename_i free
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inl ⟨Nat.lt_of_not_le free, computed.symm⟩

/-- Along the admissions of the loop, each member of the final core was in the starting core or
was admitted, and a starting member that leaves was displaced by an admitted entrant with strictly
more effective balance. -/
theorem AdmitChain.members {s : RingState preset}
    {core entered core' : List ValidatorIndex}
    (chain : AdmitChain rc s core entered core') :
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
    (computed : admitEntrants rc s core entrants budget = .ok (core', waiting)) :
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
and leaves was outranked by an entrant with strictly more effective balance. During an inactivity
leak no entrant is admitted, so the new core is exactly the kept members. -/
theorem updateCore_members {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : updateCore config rc s epoch candidates = .ok (s', core)) :
    ∃ before previous, subChecked epoch 1 = .ok before ∧ getAttestingSet s before = .ok previous ∧
      (∀ i ∈ core, i ∈ keptCore previous candidates ∨
        i ∈ getCoreEntrants s (keptCore previous candidates) candidates) ∧
      ∀ i ∈ previous.core, i ∈ candidates → i ∉ core →
        ∃ j ∈ getCoreEntrants s (keptCore previous candidates) candidates,
          effectiveBalanceOf s i < effectiveBalanceOf s j := by
  obtain ⟨before, previous, admitted, subOk, previousOk, rfl,
    kept | ⟨budget, waiting, admittedOk⟩⟩ := updateCore_reaches computed
  · -- During a leak every kept member stays, so no candidate of the previous core leaves.
    subst kept
    refine ⟨before, previous, subOk, previousOk,
      fun i member => .inl ((List.mergeSort_perm _ _).mem_iff.mp member),
      fun i member candidate out => absurd ((List.mergeSort_perm _ _).mem_iff.mpr ?_) out⟩
    exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨member, by simpa using candidate⟩)
  obtain ⟨from_, displaced⟩ := admitEntrants_members admittedOk
  refine ⟨before, previous, subOk, previousOk,
    fun i member => from_ i ((List.mergeSort_perm _ _).mem_iff.mp member),
    fun i member candidate out => displaced i ?_ fun inAdmitted =>
      out ((List.mergeSort_perm _ _).mem_iff.mpr inAdmitted)⟩
  -- A previous member that is still a candidate is kept at the start.
  exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨member, by simpa using candidate⟩)

/-- **N1, no exiting entrant.** Every member of the new core that was not in the previous core
has no exit epoch. -/
theorem updateCore_entrant_notExiting {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : updateCore config rc s epoch candidates = .ok (s', core)) :
    ∃ before previous, subChecked epoch 1 = .ok before ∧ getAttestingSet s before = .ok previous ∧
      ∀ i ∈ core, i ∉ previous.core → exitEpochOf s i = FAR_FUTURE_EPOCH := by
  obtain ⟨before, previous, subOk, previousOk, from_, -⟩ := updateCore_members computed
  refine ⟨before, previous, subOk, previousOk, fun i member outside => ?_⟩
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
epoch that was not in the previous core, as `getAttestingSet` reads it, has no exit epoch. -/
theorem processAttestingSetUpdate_entrant_notExiting {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch before previous, updateEpoch s epoch ∧ subChecked epoch 1 = .ok before ∧
      getAttestingSet s before = .ok previous ∧
      ∀ i ∈ (t.setAt epoch).core, i ∉ previous.core → exitEpochOf s i = FAR_FUTURE_EPOCH := by
  obtain ⟨epoch, s', core, orbit, count, upd, coreOk, -, -, -, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  obtain ⟨before, previous, subOk, previousOk, notExiting⟩ :=
    updateCore_entrant_notExiting coreOk
  refine ⟨epoch, before, previous, upd, subOk, previousOk, ?_⟩
  rw [setAt_withSet]
  exact notExiting

end EthLib.Consensus.Ring
