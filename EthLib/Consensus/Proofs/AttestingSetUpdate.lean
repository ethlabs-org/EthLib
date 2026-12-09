module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Shuffle
import EthLib.Consensus.Proofs.ShufflePermutation
import Mathlib.Data.List.Nodup

/-!
# Proofs: the attesting set that an epoch update writes

`processAttestingSetUpdate` writes the set of `MIN_SEED_LOOKAHEAD + 1` epochs ahead into the ring.

Each member of that set is an attesting candidate of its epoch, so active then.

The candidates are distinct positions of the registry, so the set repeats no member.

The core drops repeats.

The orbit is drawn from candidates outside the core, and the shuffle draws each position once.

So the update keeps `AttestingSetsNodup`, `AttestingSetsInRange` and `AttestingSetsActive`.

The proofs follow lane E's membership lemmas (`review/pq-ring`, M1–M4) and L8's orbit lemma (M5).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## Lists -/

/-- A list with repeats erased has no repeat. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    have shorter : (as.filter fun b => !b == a).length < (a :: as).length :=
      Nat.lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_succ_self _)
    refine ⟨fun member => ?_, nodup_eraseDups _⟩
    have := (List.mem_filter.mp (List.mem_eraseDups.mp member)).2
    simp at this
termination_by l => l.length

/-- The value that a step of `filterMapM` returns, and no value where it fails. -/
def exceptValue {α β ε : Type} (f : α → Except ε (Option β)) (x : α) : Option β :=
  match f x with
  | .ok o => o
  | .error _ => none

/-- A successful `filterMapM` in `Except` succeeds at each step.

It is the `filterMap` of the values that the steps return. -/
theorem filterMapM_except_ok {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α} {r : List β}, l.filterMapM f = .ok r →
      (∀ x ∈ l, f x = .ok (exceptValue f x)) ∧ r = l.filterMap (exceptValue f)
  | [], r, ok => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at ok
    exact ⟨nofun, by simp [ok]⟩
  | x :: l, r, ok => by
    rw [List.filterMapM_cons] at ok
    cases fx : f x with
    | error e => simp [fx, bind, Except.bind] at ok
    | ok o =>
      have value : exceptValue f x = o := by simp [exceptValue, fx]
      simp only [fx, bind, Except.bind] at ok
      cases o with
      | none =>
        obtain ⟨each, rfl⟩ := filterMapM_except_ok ok
        refine ⟨fun y member => ?_, by simp [value]⟩
        rcases List.mem_cons.mp member with rfl | inner
        · rw [fx, value]
        · exact each y inner
      | some y =>
        cases rest : l.filterMapM f with
        | error e => simp [rest] at ok
        | ok ys =>
          simp only [rest, pure, Except.pure, Except.ok.injEq] at ok
          obtain ⟨each, rfl⟩ := filterMapM_except_ok rest
          refine ⟨fun z member => ?_, by simp [value, ← ok]⟩
          rcases List.mem_cons.mp member with rfl | inner
          · rw [fx, value]
          · exact each z inner

/-- A `filterMap` that keeps some images of a map is a sublist of that map. -/
theorem filterMap_sublist_map {α β : Type} {g : α → Option β} {h : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, g x = none ∨ g x = some (h x)) → (l.filterMap g).Sublist (l.map h)
  | [], _ => by simp
  | x :: l, each => by
    have rest := filterMap_sublist_map (l := l) fun y member =>
      each y (List.mem_cons_of_mem _ member)
    rcases each x (List.mem_cons_self ..) with none | some
    · simpa [List.filterMap_cons, none] using rest.cons (h x)
    · simpa [List.filterMap_cons, some] using rest.cons_cons (h x)

/-! ## Candidates -/

/-- The attesting candidates of an epoch repeat no index.

Each names a validator of the registry that is active at the epoch and not slashed. -/
theorem getAttestingCandidates_spec {state : BeaconState preset fork} {epoch : Epoch}
    {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates state epoch = .ok candidates) :
    candidates.Nodup ∧
      ∀ index ∈ candidates, ∃ validator, state.validators.data[index.toNat]? = some validator ∧
        isActiveValidator validator epoch = true ∧ validator.slashed = false := by
  unfold getAttestingCandidates at computed
  obtain ⟨fits, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp (mapError_ok_iff.mp computed)
  -- The positions of the candidates, each read from the registry once.
  have found : ∀ position ∈ (state.validators.data.toList.zipIdx.filterMap
      fun (validator, index) =>
        if isActiveValidator validator epoch && !validator.slashed then some index else none),
      ∃ validator, state.validators.data[position]? = some validator ∧
        isActiveValidator validator epoch = true ∧ validator.slashed = false := by
    intro position member
    obtain ⟨⟨validator, index⟩, inside, hit⟩ := List.mem_filterMap.mp member
    have read : state.validators.data[index]? = some validator := by
      simpa using List.mem_zipIdx_iff_getElem?.mp inside
    dsimp only at hit
    split at hit
    · rename_i both
      cases hit
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at both
      exact ⟨validator, read, both.1, both.2⟩
    · cases hit
  refine ⟨?_, fun index member => ?_⟩
  · refine List.Nodup.map_on (fun x member y member' same => ?_) ?_
    · have := fits x member
      have := fits y member'
      have := congrArg UInt64.toNat same
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat'] at this
      rwa [Nat.mod_eq_of_lt ‹x < 2 ^ 64›, Nat.mod_eq_of_lt ‹y < 2 ^ 64›] at this
    · -- The positions are a sublist of all positions, which repeat none.
      refine List.Nodup.sublist (filterMap_sublist_map (h := Prod.snd) fun x _ => ?_) ?_
      · dsimp only
        split <;> simp
      · rw [List.zipIdx_map_snd]
        exact List.nodup_range' ..
  · obtain ⟨position, inside, rfl⟩ := List.mem_map.mp member
    have small := fits position inside
    rw [show (position.toUInt64).toNat = position by
      simp [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]]
    exact found position inside

/-! ## The core -/

/-- The entrants of a core are candidates. -/
theorem mem_of_getCoreEntrants {state : BeaconState preset fork}
    {core candidates entrants : List ValidatorIndex}
    (computed : getCoreEntrants state core candidates = .ok entrants) :
    ∀ index ∈ entrants, index ∈ candidates := by
  unfold getCoreEntrants at computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨each, rfl⟩ := filterMapM_except_ok rankedOk
  intro index member
  obtain ⟨⟨balance, same⟩, ranked, rfl⟩ := List.mem_map.mp member
  obtain ⟨candidate, inside, value⟩ :=
    List.mem_filterMap.mp ((List.mergeSort_perm _ _).mem_iff.mp ranked)
  -- A step keeps a candidate's own index, or nothing.
  have step := each candidate inside
  rw [value] at step
  dsimp only
  revert step
  split
  · intro step; cases step
  intro step
  obtain ⟨validator, -, step⟩ := bind_ok_iff.mp step
  simp only [pure, Except.pure, Except.ok.injEq] at step
  split at step
  · cases step
    exact inside
  · cases step

/-- `enterCore` adds the entrant to the core.

When the core is full, it first removes the lowest-balance validator. -/
theorem enterCore_eq {state : BeaconState preset fork} {core core' : List ValidatorIndex}
    {index : ValidatorIndex} (computed : enterCore config state core index = .ok core') :
    ∃ lowest, core' = core.insert index ∨ core' = (core.erase lowest).insert index := by
  unfold enterCore at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨index, .inl computed.symm⟩
  obtain ⟨lowest, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  exact ⟨lowest, .inr computed.symm⟩

/-- A core with no repeat, of candidates, stays so through the entry loop over candidates. -/
theorem admitEntrants_core {state : BeaconState preset fork} {candidates : List ValidatorIndex} :
    ∀ {core entrants core' : List ValidatorIndex} {budget kept : Gwei},
      core.Nodup → (∀ index ∈ core, index ∈ candidates) →
      (∀ index ∈ entrants, index ∈ candidates) →
      admitEntrants config state core entrants budget = .ok (core', kept) →
      core'.Nodup ∧ ∀ index ∈ core', index ∈ candidates
  | core, [], core', budget, kept, nodup, inside, _, computed => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    exact computed.1 ▸ ⟨nodup, inside⟩
  | core, index :: rest, core', budget, kept, nodup, inside, entrants, computed => by
    have candidate := entrants index (List.mem_cons_self ..)
    have rest := fun i member => entrants i (List.mem_cons_of_mem _ member)
    simp only [admitEntrants] at computed
    simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      exact computed.1 ▸ ⟨nodup, inside⟩
    split at computed
    · cases computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      exact computed.1 ▸ ⟨nodup, inside⟩
    split at computed
    · cases computed
    rename_i entered enteredOk
    obtain ⟨lowest, rfl | rfl⟩ := enterCore_eq enteredOk
    · -- A free seat takes the entrant.
      refine admitEntrants_core nodup.insert (fun i member => ?_) rest computed
      rcases List.mem_insert_iff.mp member with rfl | old
      · exact candidate
      · exact inside i old
    · -- The entrant replaces the lowest-balance validator.
      refine admitEntrants_core (nodup.erase lowest).insert (fun i member => ?_) rest computed
      rcases List.mem_insert_iff.mp member with rfl | old
      · exact candidate
      · exact inside i (List.mem_of_mem_erase old)

/-- `updateCore` writes only `coreEntryBalance`, and returns a core of candidates with no repeat.
-/
theorem updateCore_spec {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : updateCore config state pq epoch candidates = .ok (after, core)) :
    (∃ kept, after = { state with coreEntryBalance := fun _ => kept }) ∧ core.Nodup ∧
      ∀ index ∈ core, index ∈ candidates := by
  unfold updateCore at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previous, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨departed, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨leak, -, computed⟩ := bind_ok_iff.mp computed
  -- The previous core, cut to the candidates, without repeats.
  have kept : ∀ index ∈ (previous.core.data.toList.filter (candidates.contains ·)).eraseDups,
      index ∈ candidates := fun index member => by
    simpa using (List.mem_filter.mp (List.mem_eraseDups.mp member)).2
  cases leak
  · -- Out of a leak the entrants enter within the budget.
    simp only [Bool.false_eq_true, ↓reduceIte] at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨entrants, entrantsOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨⟨admitted, kept'⟩, pairOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    obtain ⟨nodup, inside⟩ := admitEntrants_core (nodup_eraseDups _) kept
      (mem_of_getCoreEntrants entrantsOk) pairOk
    exact ⟨⟨kept', rfl⟩, (List.mergeSort_perm _ _).nodup_iff.mpr nodup,
      fun index member => inside index ((List.mergeSort_perm _ _).mem_iff.mp member)⟩
  · -- During a leak no validator enters, and the budget gains the departed balance.
    simp only [↓reduceIte] at computed
    obtain ⟨kept', -, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨⟨kept', rfl⟩, (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _),
      fun index member => kept index ((List.mergeSort_perm _ _).mem_iff.mp member)⟩

/-! ## The entry budget

At spec b46f3d41e every entrant is charged to the entry budget.

That holds for an entrant into a free seat and for one in place of the lowest-balance validator.

What enters in one update, plus the budget it keeps, is at most the budget it starts with.

The budget it starts with is `core_entry_balance`, plus the churn, plus what the leavers held.

During an inactivity leak nothing enters, and `core_entry_balance` gains exactly what left.

That gain has no cap.

The bound over a window of updates, and the weak subjectivity period it gives, are R4's (r716).
-/

/-- The sum of the second components of a list of pairs, on natural numbers. -/
def coreBalanceSum (entered : List (ValidatorIndex × Gwei)) : Nat :=
  (entered.map (·.2.toNat)).sum

/-- What the entry loop admits, plus the budget it keeps, is at most its budget.

Each admitted entrant is listed with its effective balance, in `entered`.

The loop keeps 0, or a budget below the effective balance of an entrant that waits. -/
theorem admitEntrants_budget {state : BeaconState preset fork} :
    ∀ {core entrants core' : List ValidatorIndex} {budget kept : Gwei},
      admitEntrants config state core entrants budget = .ok (core', kept) →
      ∃ entered : List (ValidatorIndex × Gwei),
        (∀ p ∈ entered, p.1 ∈ entrants ∧ effectiveBalanceAt state p.1 = .ok p.2) ∧
        (∀ index ∈ core', index ∈ core ∨ ∃ p ∈ entered, p.1 = index) ∧
        kept.toNat + coreBalanceSum entered ≤ budget.toNat ∧
        (kept = 0 ∨ ∃ index ∈ entrants, ∃ balance,
          effectiveBalanceAt state index = .ok balance ∧ kept.toNat < balance.toNat)
  | core, [], core', budget, kept, computed => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨[], by simp, fun index member => .inl member, by simp [coreBalanceSum], .inl rfl⟩
  | core, index :: rest, core', budget, kept, computed => by
    simp only [admitEntrants, bind, Except.bind] at computed
    split at computed
    · cases computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      exact ⟨[], by simp, fun index member => .inl member, by simp [coreBalanceSum], .inl rfl⟩
    split at computed
    · cases computed
    rename_i balance balanceOk
    split at computed
    · -- The entrant waits, and the loop keeps the budget, which is below its balance.
      rename_i waits
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      exact ⟨[], by simp, fun index member => .inl member, by simp [coreBalanceSum],
        .inr ⟨index, List.mem_cons_self .., balance, balanceOk, UInt64.lt_iff_toNat_lt.mp waits⟩⟩
    rename_i fits
    split at computed
    · cases computed
    rename_i entered enteredOk
    -- The entrant enters, and the rest of the loop runs on what is left of the budget.
    have le : balance.toNat ≤ budget.toNat :=
      Nat.le_of_not_lt fun lt => fits (UInt64.lt_iff_toNat_lt.mpr lt)
    obtain ⟨more, moreValid, moreCore, moreSum, moreKept⟩ := admitEntrants_budget computed
    refine ⟨(index, balance) :: more, fun p member => ?_, fun i member => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨List.mem_cons_self .., balanceOk⟩
      · exact ⟨List.mem_cons_of_mem _ (moreValid p member).1, (moreValid p member).2⟩
    · rcases moreCore i member with old | ⟨p, inMore, rfl⟩
      · obtain ⟨lowest, rfl | rfl⟩ := enterCore_eq enteredOk
        · rcases List.mem_insert_iff.mp old with rfl | old
          · exact .inr ⟨(i, balance), List.mem_cons_self .., rfl⟩
          · exact .inl old
        · rcases List.mem_insert_iff.mp old with rfl | old
          · exact .inr ⟨(i, balance), List.mem_cons_self .., rfl⟩
          · exact .inl (List.mem_of_mem_erase old)
      · exact .inr ⟨p, List.mem_cons_of_mem _ inMore, rfl⟩
    · have sub : (budget - balance).toNat = budget.toNat - balance.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
      simp only [coreBalanceSum, List.map_cons, List.sum_cons] at moreSum ⊢
      omega
    · rcases moreKept with zero | ⟨i, member, rest⟩
      · exact .inl zero
      · exact .inr ⟨i, List.mem_cons_of_mem _ member, rest⟩

/-- The checked sum of the effective balances of a list, from a start, lists each balance. -/
theorem foldlM_effectiveBalance_ok {state : BeaconState preset fork} :
    ∀ {indices : List ValidatorIndex} {start total : Gwei},
      indices.foldlM (fun sum index => do
          liftArith (addChecked sum (← effectiveBalanceAt state index))) start = .ok total →
      ∃ balances : List (ValidatorIndex × Gwei),
        balances.map (·.1) = indices ∧
        (∀ p ∈ balances, effectiveBalanceAt state p.1 = .ok p.2) ∧
        total.toNat = start.toNat + coreBalanceSum balances
  | [], start, total, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨[], rfl, by simp, by simp [coreBalanceSum, computed]⟩
  | index :: rest, start, total, computed => by
    simp only [List.foldlM_cons, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i next nextOk
    split at nextOk
    · cases nextOk
    rename_i balance balanceOk
    unfold liftArith Except.mapError at nextOk
    split at nextOk
    · cases nextOk
    rename_i value valueOk
    cases nextOk
    obtain ⟨balances, names, valid, sum⟩ := foldlM_effectiveBalance_ok computed
    have step := addChecked_ok_iff.mp valueOk
    refine ⟨(index, balance) :: balances, by simp [names], fun p member => ?_, ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact balanceOk
      · exact valid p member
    · simp only [coreBalanceSum, List.map_cons, List.sum_cons] at sum ⊢
      omega

/-- One `updateCore` admits at most the entry budget, and keeps the rest.

The budget is the old `coreEntryBalance`, plus the churn out of a leak, plus `departed`.

`departed` sums what the previous core validators that are no longer candidates held.

During a leak nothing enters, and `coreEntryBalance` becomes the old one plus `departed`.

Out of a leak the kept budget is 0, or below the effective balance of an entrant that waits. -/
theorem updateCore_budget {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : updateCore config state pq epoch candidates = .ok (after, core)) :
    ∃ (previous : List ValidatorIndex) (left entered : List (ValidatorIndex × Gwei)),
      (left.map (·.1) = (previous.filter (!((previous.filter (candidates.contains ·)).eraseDups
        ).contains ·)).eraseDups) ∧
      (∀ p ∈ left, effectiveBalanceAt state p.1 = .ok p.2) ∧
      (∀ p ∈ entered, effectiveBalanceAt state p.1 = .ok p.2) ∧
      (∀ index ∈ core, index ∈ previous ∨ ∃ p ∈ entered, p.1 = index) ∧
      ((entered = [] ∧ (after.coreEntryBalance pq).toNat =
          (state.coreEntryBalance pq).toNat + coreBalanceSum left) ∨
        ∃ churn, getCoreEntryChurnLimit config state = .ok churn ∧
          (after.coreEntryBalance pq).toNat + coreBalanceSum entered ≤
            (state.coreEntryBalance pq).toNat + churn.toNat + coreBalanceSum left ∧
          (after.coreEntryBalance pq = 0 ∨ ∃ index ∈ candidates, ∃ balance,
            effectiveBalanceAt state index = .ok balance ∧
              (after.coreEntryBalance pq).toNat < balance.toNat)) := by
  unfold updateCore at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨set, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨departed, departedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨left, names, leftValid, departedSum⟩ := foldlM_effectiveBalance_ok departedOk
  simp only [Nat.zero_add, show (0 : Gwei).toNat = 0 from rfl] at departedSum
  obtain ⟨leak, -, computed⟩ := bind_ok_iff.mp computed
  cases leak
  · -- Out of a leak the entrants are charged to the whole budget.
    simp only [Bool.false_eq_true, ↓reduceIte] at computed
    obtain ⟨churn, churnOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨withChurn, partialOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨budget, budgetOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨entrants, entrantsOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨⟨admitted, kept⟩, pairOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    obtain ⟨entered, enteredValid, enteredCore, enteredSum, enteredKept⟩ :=
      admitEntrants_budget pairOk
    unfold liftArith Except.mapError at partialOk budgetOk
    split at partialOk
    · cases partialOk
    rename_i partialValue partialValueOk
    cases partialOk
    split at budgetOk
    · cases budgetOk
    rename_i budgetValue budgetValueOk
    cases budgetOk
    have first := (addChecked_ok_iff.mp partialValueOk).2
    have second := (addChecked_ok_iff.mp budgetValueOk).2
    refine ⟨set.core.data.toList, left, entered, names, leftValid,
      fun p member => (enteredValid p member).2, fun index member => ?_,
      .inr ⟨churn, churnOk, by simp only; omega, ?_⟩⟩
    · rcases enteredCore index ((List.mergeSort_perm _ _).mem_iff.mp member) with old | new
      · exact .inl (List.mem_filter.mp (List.mem_eraseDups.mp old)).1
      · exact .inr new
    · rcases enteredKept with zero | ⟨index, member, balance, balanceOk, below⟩
      · exact .inl zero
      · exact .inr ⟨index, mem_of_getCoreEntrants entrantsOk index member, balance, balanceOk,
          below⟩
  · -- During a leak nothing enters, and the budget gains what left.
    simp only [↓reduceIte] at computed
    obtain ⟨kept, keptOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    unfold liftArith Except.mapError at keptOk
    split at keptOk
    · cases keptOk
    rename_i value valueOk
    cases keptOk
    refine ⟨set.core.data.toList, left, [], names, leftValid, by simp, fun index member => ?_,
      .inl ⟨rfl, ?_⟩⟩
    · exact .inl (List.mem_filter.mp (List.mem_eraseDups.mp
        ((List.mergeSort_perm _ _).mem_iff.mp member))).1
    · simp only
      have := (addChecked_ok_iff.mp valueOk).2
      omega

/-! ## The orbit -/

/-- A draw of the orbit reads the pool at the shuffled position of its number. -/
private theorem orbitDraw_ok {pool : List ValidatorIndex} {count : UInt64} {seed : Bytes32}
    {k : Nat} {index : ValidatorIndex}
    (computed : (do
        let position ← (computeShuffledIndex preset k.toUInt64 count seed).mapError .shuffle
        match pool[position.toNat]? with
        | some index => pure index
        | none => throw (AccessorError.indexOutOfRange position) :
        Except AccessorError ValidatorIndex) = .ok index) :
    ∃ position, computeShuffledIndex preset k.toUInt64 count seed = .ok position ∧
      pool[position.toNat]? = some index := by
  obtain ⟨position, positionOk, read⟩ := bind_ok_iff.mp computed
  refine ⟨position, mapError_ok_iff.mp positionOk, ?_⟩
  revert read
  split
  · rename_i found
    intro read
    simp only [pure, Except.pure, Except.ok.injEq] at read
    exact read ▸ found
  · intro read
    cases read

/-- The orbit is drawn from the pool, and repeats no member when the pool repeats none.

The shuffle draws each position of the pool at most once. -/
theorem computeOrbit_spec {state : BeaconState preset fork} {epoch : Epoch}
    {pool orbit : List ValidatorIndex}
    (computed : computeOrbit config state epoch pool = .ok orbit) :
    (∀ index ∈ orbit, index ∈ pool) ∧ (pool.Nodup → orbit.Nodup) := by
  unfold computeOrbit at computed
  obtain ⟨seed, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, countOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨drawn, drawnOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  have countNat := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp countOk)).2
  obtain ⟨length, each⟩ := mapM_eq_ok_iff.mp drawnOk
  -- The draw of number `k` reads the pool at its shuffled position.
  have draw : ∀ k (lt : k < drawn.length), ∃ position,
      computeShuffledIndex preset k.toUInt64 count seed = .ok position ∧
        pool[position.toNat]? = some drawn[k] := by
    intro k lt
    have inRange : k < (List.range (min config.ORBIT_SIZE.toNat pool.length)).length :=
      length ▸ lt
    have step := each k inRange
    rw [List.getElem_range] at step
    exact orbitDraw_ok step
  refine ⟨fun index member => ?_, fun nodup => ?_⟩
  · obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem ((List.mergeSort_perm _ _).mem_iff.mp member)
    obtain ⟨position, -, read⟩ := draw k lt
    exact List.mem_of_getElem? read
  · apply (List.mergeSort_perm _ _).nodup_iff.mpr
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro j k lt kLt same
    have jLt : j < drawn.length := Nat.lt_trans lt kLt
    obtain ⟨first, firstOk, firstRead⟩ := draw j jLt
    obtain ⟨second, secondOk, secondRead⟩ := draw k kLt
    rw [List.getElem?_eq_getElem jLt, List.getElem?_eq_getElem kLt, Option.some.injEq] at same
    -- Both numbers are below the size of the pool, which the count holds.
    have size : drawn.length ≤ pool.length := by
      rw [length, List.length_range]
      exact Nat.min_le_right _ _
    have countEq : count.toNat = pool.length := countNat
    have sizeEq : UInt64.size = 2 ^ 64 := rfl
    have below : ∀ n, n < drawn.length → n.toUInt64 < count := fun n nLt => by
      rw [UInt64.lt_iff_toNat_lt, countEq, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt']
      · omega
      · have := count.toNat_lt
        omega
    -- The shuffle succeeded, so the count fits `2^40`.
    have fits : count.toNat ≤ 2 ^ 40 := by
      by_contra large
      rw [computeShuffledIndex_of_large (below j jLt) (Nat.lt_of_not_le large)] at firstOk
      cases firstOk
    rw [computeShuffledIndex_eq (below j jLt) fits, Except.ok.injEq] at firstOk
    rw [computeShuffledIndex_eq (below k kLt) fits, Except.ok.injEq] at secondOk
    subst firstOk secondOk
    have smallJ : (j.toUInt64).toNat = j := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt']
      have := count.toNat_lt
      omega
    have smallK : (k.toUInt64).toNat = k := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt']
      have := count.toNat_lt
      omega
    rw [smallJ] at firstRead
    rw [smallK] at secondRead
    have jPos := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
      (seed := seed) (show j < count.toNat by omega)
    have kPos := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
      (seed := seed) (show k < count.toNat by omega)
    have count64 := count.toNat_lt
    rw [UInt64.toNat_ofNat_of_lt' (by omega)] at firstRead secondRead
    obtain ⟨firstIn, firstEq⟩ := List.getElem?_eq_some_iff.mp firstRead
    obtain ⟨secondIn, secondEq⟩ := List.getElem?_eq_some_iff.mp secondRead
    have positions := (nodup.getElem_inj_iff).mp (firstEq.trans (same.trans secondEq.symm))
    have := Shuffle.shuffledIndex_injective (show j < count.toNat by omega)
      (show k < count.toNat by omega) positions
    omega

/-! ## The attesting set -/

/-- `toAttestingSetIndices` keeps the list. -/
theorem toAttestingSetIndices_ok {indices : List ValidatorIndex}
    {stored : AttestingSetIndices preset}
    (computed : toAttestingSetIndices indices = .ok stored) : stored.data.toList = indices := by
  unfold toAttestingSetIndices at computed
  split at computed
  · cases computed
    rfl
  · cases computed

/-- The attesting set of a core of candidates holds candidates.

It repeats none when the core and the candidates repeat none. -/
theorem computeAttestingSet_spec {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {attestingSet : AttestingSet preset}
    (computed : computeAttestingSet config state epoch core candidates = .ok attestingSet)
    (inside : ∀ index ∈ core, index ∈ candidates) :
    attestingSet.epoch = epoch ∧ (∀ index ∈ attestingSet.members, index ∈ candidates) ∧
      (core.Nodup → candidates.Nodup → attestingSet.members.Nodup) := by
  unfold computeAttestingSet at computed
  obtain ⟨orbit, orbitOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedCore, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedOrbit, storedOrbitOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨fromPool, orbitNodup⟩ := computeOrbit_spec orbitOk
  have members : (AttestingSet.members ⟨epoch, storedCore, storedOrbit, count⟩).Perm
      (core ++ orbit) := by
    unfold AttestingSet.members
    rw [toAttestingSetIndices_ok coreOk, toAttestingSetIndices_ok storedOrbitOk]
    exact List.mergeSort_perm _ _
  refine ⟨rfl, fun index member => ?_, fun coreNodup candidatesNodup => ?_⟩
  · rcases List.mem_append.mp (members.mem_iff.mp member) with fromCore | fromOrbit
    · exact inside index fromCore
    · exact (List.mem_filter.mp (fromPool index fromOrbit)).1
  · apply members.nodup_iff.mpr
    refine List.nodup_append.mpr ⟨coreNodup, orbitNodup (candidatesNodup.filter _), ?_⟩
    intro a inCore b inOrbit same
    subst same
    have outside := (List.mem_filter.mp (fromPool a inOrbit)).2
    simp [inCore] at outside

/-! ## The update -/

/-- `processAttestingSetUpdate` keeps the registry and the fork versions.

It writes one attesting set, of its update epoch.

Each member is in the registry and active at that epoch.

The set repeats no member.

Every other read of the ring returns what it returned before. -/
theorem processAttestingSetUpdate_spec {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after) :
    after.validators = state.validators ∧ after.forkVersions = state.forkVersions ∧
      ∃ (epoch : Epoch) (written : AttestingSet preset),
        (∀ index ∈ written.members, ∃ validator,
          state.validators.data[index.toNat]? = some validator ∧
            isActiveValidator validator epoch = true) ∧
        written.members.Nodup ∧
        ∀ (late : .pq ≤ fork) (read : Epoch) (attestingSet : AttestingSet preset),
          getAttestingSet after late read = .ok attestingSet →
            (read = epoch ∧ attestingSet = written) ∨
              getAttestingSet state late read = .ok attestingSet := by
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, coreNodup, coreInside⟩ := updateCore_spec coreOk
  obtain ⟨candidatesNodup, active⟩ := getAttestingCandidates_spec candidatesOk
  obtain ⟨writtenEpoch, writtenInside, writtenNodup⟩ :=
    computeAttestingSet_spec writtenOk coreInside
  refine ⟨rfl, rfl, epoch, written, fun index member => ?_,
    writtenNodup coreNodup candidatesNodup, ?_⟩
  · obtain ⟨validator, found, isActive, -⟩ := active index (writtenInside index member)
    exact ⟨validator, found, isActive⟩
  intro late read attestingSet readOk
  unfold getAttestingSet at readOk ⊢
  dsimp only at readOk ⊢
  by_cases early : read < state.forkVersions.epoch
  · simp only [early, ↓reduceIte] at readOk ⊢
    exact .inr readOk
  simp only [early, ↓reduceIte] at readOk ⊢
  by_cases same : epoch % preset.ATTESTING_SET_EPOCHS = read % preset.ATTESTING_SET_EPOCHS
  · -- The slot of the update epoch holds the written set, whose epoch must be the read.
    rw [show readCircular ring read = .ok written by
      rw [← readCircular_writeCircular ringOk]
      unfold readCircular
      split
      · rfl
      · simp only [Except.ok.injEq]
        congr 2
        exact same.symm] at readOk
    simp only [bind, Except.bind] at readOk
    split at readOk
    · rename_i fresh
      simp only [pure, Except.pure, Except.ok.injEq] at readOk
      refine .inl ⟨?_, readOk.symm⟩
      rw [← writtenEpoch]
      simpa using (beq_iff_eq.mp fresh).symm
    · simp [throw, throwThe, MonadExceptOf.throw] at readOk
  · rw [readCircular_writeCircular_of_ne ringOk same] at readOk
    exact .inr readOk

/-- The update keeps the attesting sets without repeats. -/
theorem AttestingSetsNodup.of_processAttestingSetUpdate {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after)
    (nodup : AttestingSetsNodup state) : AttestingSetsNodup after := by
  obtain ⟨-, -, epoch, written, -, writtenNodup, reads⟩ := processAttestingSetUpdate_spec computed
  intro late read attestingSet readOk
  rcases reads late read attestingSet readOk with ⟨-, rfl⟩ | old
  · exact writtenNodup
  · exact nodup late read attestingSet old

/-- The update keeps every member of an attesting set in the registry. -/
theorem AttestingSetsInRange.of_processAttestingSetUpdate {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after)
    (inRange : AttestingSetsInRange state) : AttestingSetsInRange after := by
  obtain ⟨validators, -, epoch, written, active, -, reads⟩ :=
    processAttestingSetUpdate_spec computed
  intro late read attestingSet readOk index member
  rw [validators]
  rcases reads late read attestingSet readOk with ⟨-, rfl⟩ | old
  · obtain ⟨_, found, -⟩ := active index member
    exact (Array.getElem?_eq_some_iff.mp found).1
  · exact inRange late read attestingSet old index member

/-- The update keeps every member of an attesting set active at the set's epoch. -/
theorem AttestingSetsActive.of_processAttestingSetUpdate {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after)
    (active : AttestingSetsActive state) : AttestingSetsActive after := by
  obtain ⟨validators, -, epoch, written, writtenActive, -, reads⟩ :=
    processAttestingSetUpdate_spec computed
  intro late read attestingSet readOk index member validator found
  rw [validators] at found
  rcases reads late read attestingSet readOk with ⟨rfl, rfl⟩ | old
  · obtain ⟨other, read', isActive⟩ := writtenActive index member
    rw [found, Option.some.injEq] at read'
    exact read' ▸ isActive
  · exact active late read attestingSet old index member validator found

end EthLib.Consensus
