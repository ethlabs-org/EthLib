module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Shuffle
import EthLib.Consensus.Proofs.ShufflePermutation
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

/-!
# Proofs: the attesting set that an epoch update writes

`processAttestingSetUpdate` writes the set of `MIN_SEED_LOOKAHEAD + 1` epochs ahead into the ring.

Each member of that set is an attesting candidate of its epoch, so active then.

The candidates are distinct positions of the registry, so the set repeats no member.

The core drops repeats.

The orbit is drawn from candidates outside the core, and the shuffle draws each position once.

So the update keeps `AttestingSetsNodup`, `AttestingSetsInRange` and `AttestingSetsActive`.

The mainnet and minimal parameters also fit the bound of the set's lists (`AttestingSetFits`).

The proofs follow the membership lemmas of `review/pq-ring` (M1–M4) and L8's orbit lemma (M5).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
variable {epoch : Epoch}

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
    (computed : getCoreEntrants state epoch core candidates = .ok entrants) :
    ∀ index ∈ entrants, index ∈ candidates := by
  unfold getCoreEntrants at computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨each, rfl⟩ := filterMapM_except_ok rankedOk
  intro index member
  obtain ⟨rank, ranked, rfl⟩ := List.mem_map.mp member
  obtain ⟨candidate, inside, value⟩ :=
    List.mem_filterMap.mp ((Base.mergeSort_perm _ _).mem_iff.mp ranked)
  -- A step keeps a candidate's own index, or nothing.
  have step := each candidate inside
  rw [value] at step
  revert step
  split
  · intro step; cases step
  intro step
  obtain ⟨validator, -, step⟩ := bind_ok_iff.mp step
  split at step
  · cases step
  obtain ⟨returned, rankOk, step⟩ := bind_ok_iff.mp step
  cases step
  -- The seeded hash orders the ranks but never changes their validator index.
  unfold coreRank at rankOk
  obtain ⟨_, -, rankOk⟩ := bind_ok_iff.mp rankOk
  obtain ⟨_, -, rankOk⟩ := bind_ok_iff.mp rankOk
  cases rankOk
  exact inside

/-- `enterCore` adds the entrant to the core.

With a free seat (`core.length < CORE_SIZE`) it inserts the entrant.

Otherwise `getLowestBalanceCoreValidator` selects `lowest`, which the entrant replaces. -/
theorem enterCore_eq {state : BeaconState preset fork} {core core' : List ValidatorIndex}
    {index : ValidatorIndex} (computed : enterCore config state epoch core index = .ok core') :
    (core.length < config.CORE_SIZE.toNat ∧ core' = core.insert index) ∨
      (config.CORE_SIZE.toNat ≤ core.length ∧ ∃ lowest,
        getLowestBalanceCoreValidator state epoch core = .ok lowest ∧
          core' = (core.erase lowest).insert index) := by
  unfold enterCore at computed
  split at computed
  · rename_i free
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inl ⟨free, computed.symm⟩
  rename_i full
  obtain ⟨lowest, lowestOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  exact .inr ⟨Nat.le_of_not_lt full, lowest, lowestOk, computed.symm⟩

/-- A core with no repeat, of candidates, stays so through the entry loop over candidates. -/
theorem admitEntrants_core {state : BeaconState preset fork} {candidates : List ValidatorIndex} :
    ∀ {core entrants core' : List ValidatorIndex} {budget kept : Gwei},
      core.Nodup → (∀ index ∈ core, index ∈ candidates) →
      (∀ index ∈ entrants, index ∈ candidates) →
      admitEntrants config state epoch core entrants budget = .ok (core', kept) →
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
    rcases enterCore_eq enteredOk with ⟨-, rfl⟩ | ⟨-, lowest, -, rfl⟩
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
  split at computed
  swap
  · -- An empty retained core can refill even during a leak (PQ `update_core`, bc90a2e25).
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨entrants, entrantsOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨⟨admitted, kept'⟩, pairOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    obtain ⟨nodup, inside⟩ := admitEntrants_core (nodup_eraseDups _) kept
      (mem_of_getCoreEntrants entrantsOk) pairOk
    exact ⟨⟨kept', rfl⟩, (Base.mergeSort_perm _ _).nodup_iff.mpr nodup,
      fun index member => inside index ((Base.mergeSort_perm _ _).mem_iff.mp member)⟩
  · -- During a leak a nonempty retained core banks the departed balance.
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨⟨_, rfl⟩, (Base.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _),
      fun index member => kept index ((Base.mergeSort_perm _ _).mem_iff.mp member)⟩

/-! ## The core update of spec 4f23e3e64 -/

/-- A rank that `getCoreRank` reads names its validator last. -/
theorem getCoreRank_index {state : BeaconState preset fork} {index : ValidatorIndex}
    {rank : Gwei × Nat × ValidatorIndex} (read : getCoreRank state epoch index = .ok rank) :
    rank.2.2 = index := by
  unfold getCoreRank at read
  obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
  unfold coreRank at read
  obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
  obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
  cases read
  rfl

/-- `sortByCoreRank` reorders the indices it is given. -/
theorem sortByCoreRank_perm {state : BeaconState preset fork} {indices sorted : List ValidatorIndex}
    (computed : sortByCoreRank state epoch indices = .ok sorted) : sorted.Perm indices := by
  unfold sortByCoreRank at computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  have names : ranked.map (·.2.2) = indices.map id :=
    map_of_mapM_ok (fun _ _ read => getCoreRank_index read) rankedOk
  rw [List.map_id] at names
  exact names ▸ (Base.mergeSort_perm _ _).map _

/-- The effective balance at an index as a natural number, 0 where the read fails. -/
def effectiveBalanceNat (state : BeaconState preset fork) (index : ValidatorIndex) : Nat :=
  match effectiveBalanceAt state index with
  | .ok balance => balance.toNat
  | .error _ => 0

/-- A read effective balance is the natural number that `effectiveBalanceNat` gives. -/
theorem effectiveBalanceNat_of_ok {state : BeaconState preset fork} {index : ValidatorIndex}
    {balance : Gwei} (read : effectiveBalanceAt state index = .ok balance) :
    effectiveBalanceNat state index = balance.toNat := by
  simp [effectiveBalanceNat, read]

/-- The cost of an entrant: its effective balance for a free seat.

A displacement adds twice the effective balance of the last staying validator.
-/
theorem coreEntrantCost_ok {state : BeaconState preset fork} {staying : List ValidatorIndex}
    {displaces : Bool} {balance cost : Gwei}
    (computed : coreEntrantCost state staying displaces balance = .ok cost) :
    (displaces = false → cost = balance) ∧
      (displaces = true → ∃ front lowest, staying = front ++ [lowest] ∧
        ∃ displaced : Gwei, effectiveBalanceAt state lowest = .ok displaced ∧
          cost.toNat = balance.toNat + 2 * displaced.toNat) := by
  unfold coreEntrantCost at computed
  cases displaces
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨fun _ => computed.symm, fun no => by cases no⟩
  · simp only [↓reduceIte] at computed
    refine ⟨fun no => (by cases no), fun _ => ?_⟩
    cases last : staying.getLast? with
    | none => simp [last, throw, throwThe, MonadExceptOf.throw] at computed
    | some lowest =>
      simp only [last] at computed
      obtain ⟨front, hfront⟩ := List.getLast?_eq_some_iff.mp last
      obtain ⟨displaced, displacedOk, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨twice, twiceOk, computed⟩ := bind_ok_iff.mp computed
      have twiceNat := (mulChecked_ok_iff.mp (mapError_ok_iff.mp twiceOk)).2
      have costNat := (addChecked_ok_iff.mp (mapError_ok_iff.mp computed)).2
      refine ⟨front, lowest, hfront, displaced, displacedOk, ?_⟩
      rw [costNat, twiceNat]
      rfl

/-- A read of an effective balance fails only out of range, never on an empty core. -/
theorem effectiveBalanceAt_ne_emptyCore {state : BeaconState preset fork}
    {index : ValidatorIndex} : effectiveBalanceAt state index ≠ .error .emptyCore := by
  simp only [effectiveBalanceAt, getValidator]
  split <;> simp [bind, Except.bind, pure, Except.pure]

/-- The cost fails on an empty core only for an entrant that displaces with no validator staying. -/
theorem coreEntrantCost_ne_emptyCore {state : BeaconState preset fork}
    {staying : List ValidatorIndex} {displaces : Bool} {balance : Gwei}
    (stays : displaces = true → staying ≠ []) :
    coreEntrantCost state staying displaces balance ≠ .error .emptyCore := by
  unfold coreEntrantCost
  cases displaces
  · simp [pure, Except.pure]
  · simp only [↓reduceIte]
    cases last : staying.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp last) (stays rfl)
    | some lowest =>
      intro failed
      cases read : effectiveBalanceAt state lowest with
      | error e =>
        simp only [read, bind, Except.bind, Except.error.injEq] at failed
        subst failed
        exact effectiveBalanceAt_ne_emptyCore read
      | ok displaced =>
        -- The arithmetic fails only with an arithmetic error.
        simp only [read, bind, Except.bind, liftArith, Except.mapError] at failed
        cases twice : mulChecked 2 displaced with
        | error e => simp [twice] at failed
        | ok twice' =>
          simp only [twice] at failed
          cases sum : addChecked balance twice' <;> simp [sum] at failed

/-- The entry walk of `compute_core_indices_and_update_churn`, as a whole.

It admits a prefix `entered` of the entrants, after the entrants already admitted.

It pops a suffix `displaced` of the staying validators, the last-ranked first.

The seats stay within `CORE_SIZE`, or within the seats already held when those exceed it.

It spends exactly what it charges.

The budget is the budget left, plus each admitted entrant's effective balance.

It adds twice the effective balance of each validator displaced.

When it stops before the last entrant, the budget left is below that entrant's cost.

So it is below `3 * B` when every effective balance it reads is at most `B`. -/
theorem walkCoreEntrants_spec {state : BeaconState preset fork} :
    ∀ {staying admitted entrants : List ValidatorIndex} {budget : Gwei}
      {staying' admitted' : List ValidatorIndex} {left : Gwei},
      walkCoreEntrants config state staying admitted entrants budget =
        .ok (staying', admitted', left) →
      ∃ entered displaced, entered <+: entrants ∧ admitted' = admitted ++ entered ∧
        staying = staying' ++ displaced ∧
        staying'.length + admitted'.length ≤
          max config.CORE_SIZE.toNat (staying.length + admitted.length) ∧
        budget.toNat = left.toNat + (entered.map (effectiveBalanceNat state)).sum +
          2 * (displaced.map (effectiveBalanceNat state)).sum ∧
        (∀ B, (∀ index balance, effectiveBalanceAt state index = .ok balance →
            balance.toNat ≤ B) →
          entered.length < entrants.length → left.toNat < 3 * B) ∧
        displaced.length ≤ entered.length
  | staying, admitted, [], budget, staying', admitted', left, computed => by
    simp only [walkCoreEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl, rfl⟩ := computed
    exact ⟨[], [], List.nil_prefix, by simp, by simp, Nat.le_max_right _ _, by simp,
      fun _ _ short => absurd short (Nat.not_lt_zero _), Nat.le_refl _⟩
  | staying, admitted, index :: rest, budget, staying', admitted', left, computed => by
    unfold walkCoreEntrants at computed
    obtain ⟨balance, balanceOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨cost, costOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨free, displacing⟩ := coreEntrantCost_ok costOk
    have balanceNat := effectiveBalanceNat_of_ok balanceOk
    split at computed
    · -- The entrant waits: nothing more enters, and the budget is below its cost.
      rename_i waits
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl, rfl⟩ := computed
      refine ⟨[], [], List.nil_prefix, by simp, by simp, Nat.le_max_right _ _, by simp,
        fun B bounded _ => ?_, Nat.le_refl _⟩
      have below := UInt64.lt_iff_toNat_lt.mp waits
      have own := bounded index balance balanceOk
      cases displaces : decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length)
      · rw [free displaces] at below
        omega
      · obtain ⟨-, lowest, -, displaced, displacedOk, costNat⟩ := displacing displaces
        have other := bounded lowest displaced displacedOk
        omega
    · -- The entrant enters, and the walk goes on with the budget less its cost.
      rename_i enters
      have within : cost ≤ budget := UInt64.not_lt.mp enters
      have subNat : (budget - cost).toNat = budget.toNat - cost.toNat :=
        UInt64.toNat_sub_of_le _ _ within
      have withinNat := UInt64.le_iff_toNat_le.mp within
      obtain ⟨entered, displaced, prefixOk, admittedEq, stayingEq, seats, spent, stops, pops⟩ :=
        walkCoreEntrants_spec computed
      rw [subNat] at spent
      have prefixCons : index :: entered <+: index :: rest :=
        List.cons_prefix_cons.mpr ⟨rfl, prefixOk⟩
      have admittedCons : admitted' = admitted ++ index :: entered := by simp [admittedEq]
      have stopsCons : ∀ B, (∀ index balance, effectiveBalanceAt state index = .ok balance →
          balance.toNat ≤ B) → (index :: entered).length < (index :: rest).length →
            left.toNat < 3 * B :=
        fun B bounded short => stops B bounded (by simpa using short)
      cases displaces : decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length)
      · -- A free seat: no one leaves.
        simp only [displaces, Bool.false_eq_true, ↓reduceIte] at stayingEq seats
        have open' : staying.length + admitted.length < config.CORE_SIZE.toNat := by
          simpa using displaces
        rw [free displaces] at withinNat spent
        refine ⟨index :: entered, displaced, prefixCons, admittedCons, stayingEq, ?_, ?_,
          stopsCons, Nat.le_succ_of_le pops⟩
        · simp only [List.length_append, List.length_singleton] at seats
          omega
        · simp only [List.map_cons, List.sum_cons, balanceNat]
          omega
      · -- A displacement: the last staying validator leaves.
        obtain ⟨front, lowest, rfl, displacedBalance, displacedOk, costNat⟩ :=
          displacing displaces
        simp only [displaces, ↓reduceIte, List.dropLast_concat] at stayingEq seats
        refine ⟨index :: entered, displaced ++ [lowest], prefixCons, admittedCons,
          by simp [stayingEq], ?_, ?_, stopsCons, by simpa using pops⟩
        · simp only [List.length_append, List.length_singleton] at seats ⊢
          omega
        · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, balanceNat,
            effectiveBalanceNat_of_ok displacedOk]
          omega

/-- The walk never reads the last staying validator of an empty list.

That holds when the entrants left to walk fit the seats beside those admitted.

So an entrant displaces only while a validator stays.
-/
theorem walkCoreEntrants_ne_emptyCore {state : BeaconState preset fork} :
    ∀ {staying admitted entrants : List ValidatorIndex} {budget : Gwei},
      admitted.length + entrants.length ≤ config.CORE_SIZE.toNat →
      walkCoreEntrants config state staying admitted entrants budget ≠ .error .emptyCore
  | staying, admitted, [], budget, _ => by simp [walkCoreEntrants, pure, Except.pure]
  | staying, admitted, index :: rest, budget, fits => by
    simp only [List.length_cons] at fits
    unfold walkCoreEntrants
    intro failed
    cases read : effectiveBalanceAt state index with
    | error e =>
      simp only [read, bind, Except.bind, Except.error.injEq] at failed
      subst failed
      exact effectiveBalanceAt_ne_emptyCore read
    | ok balance =>
      simp only [read, bind, Except.bind] at failed
      -- A displacing entrant has a validator staying: the admitted ones fill fewer seats.
      have stays : decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length) = true →
          staying ≠ [] := by
        intro displaces empty
        subst empty
        simp only [List.length_nil, Nat.zero_add, decide_eq_true_eq] at displaces
        omega
      cases cost : coreEntrantCost state staying
          (decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length)) balance with
      | error e =>
        simp only [cost] at failed
        cases failed
        exact coreEntrantCost_ne_emptyCore stays cost
      | ok cost =>
        simp only [cost] at failed
        split at failed
        · simp [pure, Except.pure] at failed
        · have fits' : (admitted ++ [index]).length + rest.length ≤ config.CORE_SIZE.toNat := by
            simp only [List.length_append, List.length_singleton]
            omega
          exact walkCoreEntrants_ne_emptyCore fits' failed

/-- The candidates that are not exiting are a sublist of the candidates. -/
theorem nonExiting_sublist {state : BeaconState preset fork}
    {candidates nonExiting : List ValidatorIndex}
    (computed : candidates.filterMapM (fun index => do
      return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index
        else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) =
      .ok nonExiting) :
    nonExiting.Sublist candidates := by
  obtain ⟨each, rfl⟩ := filterMapM_except_ok computed
  refine (filterMap_sublist_map (h := id) fun x member => ?_).trans (by simp)
  have step := each x member
  generalize exceptValue _ x = value at step ⊢
  simp only [bind, Except.bind] at step
  split at step
  · cases step
  simp only [pure, Except.pure, Except.ok.injEq] at step
  subst step
  split <;> simp

/-- A validator of the registry that is active at the epoch and not slashed is a candidate.

So a validator that is not a candidate was slashed, is not yet active or has exited. -/
theorem mem_getAttestingCandidates {state : BeaconState preset fork} {epoch : Epoch}
    {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates state epoch = .ok candidates) {index : ValidatorIndex}
    {validator : Validator} (read : state.validators.data[index.toNat]? = some validator)
    (active : isActiveValidator validator epoch = true) (unslashed : validator.slashed = false) :
    index ∈ candidates := by
  unfold getAttestingCandidates at computed
  obtain ⟨-, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp (mapError_ok_iff.mp computed)
  refine List.mem_map.mpr ⟨index.toNat, List.mem_filterMap.mpr
    ⟨(validator, index.toNat), ?_, ?_⟩, by simp [Nat.toUInt64_eq]⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using read)
  · simp [active, unslashed]

/-- A candidate that is not exiting is in the registry, with exit epoch `FAR_FUTURE_EPOCH`. -/
theorem mem_nonExiting {state : BeaconState preset fork}
    {candidates nonExiting : List ValidatorIndex}
    (computed : candidates.filterMapM (fun index => do
      return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index
        else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) =
      .ok nonExiting) {index : ValidatorIndex} (member : index ∈ nonExiting) :
    ∃ validator, state.validators.data[index.toNat]? = some validator ∧
      validator.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨each, rfl⟩ := filterMapM_except_ok computed
  obtain ⟨x, inside, kept⟩ := List.mem_filterMap.mp member
  have step := each x inside
  generalize exceptValue _ x = value at step kept
  simp only [bind, Except.bind] at step
  split at step
  · cases step
  rename_i validator read
  simp only [pure, Except.pure, Except.ok.injEq] at step
  subst step
  -- The lookup reads the registry at the index.
  have found : state.validators.data[x.toNat]? = some validator := by
    unfold getValidator at read
    split at read
    · rename_i found
      cases read
      exact found
    · cases read
  split at kept
  · rename_i far
    cases kept
    exact ⟨validator, found, by simpa using far⟩
  · cases kept

/-- The previous core validators that are still active, as the core update filters them.

They are a sublist of the previous core.

A validator is among them exactly when it is in the previous core, in the registry and active.
-/
theorem activeKept_spec {state : BeaconState preset fork} {epoch : Epoch}
    {previous active : List ValidatorIndex}
    (computed : previous.filterMapM (fun index => do
      return if isActiveValidator (← getValidator state index) epoch then some index
        else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) =
      .ok active) :
    active.Sublist previous ∧ ∀ index, index ∈ active ↔ index ∈ previous ∧
      ∃ validator, state.validators.data[index.toNat]? = some validator ∧
        isActiveValidator validator epoch = true := by
  obtain ⟨each, rfl⟩ := filterMapM_except_ok computed
  -- Each step reads the registry, and keeps the index when the validator is active.
  have step : ∀ x ∈ previous, ∃ validator, state.validators.data[x.toNat]? = some validator ∧
      exceptValue (fun index => do
        return if isActiveValidator (← getValidator state index) epoch then some index
          else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) x =
        if isActiveValidator validator epoch then some x else none := by
    intro x member
    have read := each x member
    generalize exceptValue _ x = value at read ⊢
    simp only [bind, Except.bind] at read
    split at read
    · cases read
    rename_i validator found
    simp only [pure, Except.pure, Except.ok.injEq] at read
    refine ⟨validator, ?_, read.symm⟩
    unfold getValidator at found
    split at found
    · rename_i inRegistry
      cases found
      exact inRegistry
    · cases found
  refine ⟨(filterMap_sublist_map (h := id) fun x member => ?_).trans (by simp), fun index => ?_⟩
  · obtain ⟨validator, -, value⟩ := step x member
    rw [value]
    split <;> simp
  constructor
  · intro member
    obtain ⟨x, inside, kept⟩ := List.mem_filterMap.mp member
    obtain ⟨validator, found, value⟩ := step x inside
    rw [value] at kept
    split at kept
    · rename_i isActive
      cases kept
      exact ⟨inside, validator, found, isActive⟩
    · cases kept
  · rintro ⟨inside, validator, found, isActive⟩
    obtain ⟨validator', found', value⟩ := step index inside
    rw [found] at found'
    cases found'
    exact List.mem_filterMap.mpr ⟨index, inside, by rw [value, isActive]; rfl⟩

/-- `computeCoreIndicesFrom`, case by case.

It reads the set of the epoch before.

It keeps the previous core validators that are still active (`active`, see `activeKept_spec`).

During a leak with a nonempty `active` the state is unchanged.

The core is then the previous core less the validators that are no longer active, in its order.

Otherwise the budget is the carry plus the core entry churn.

The entrants are candidates that are not exiting and not in the core, at most `CORE_SIZE`.

They repeat none when the candidates repeat none.

The walk starts from the core in rank order and admits a prefix of the entrants.

It pops a suffix `displaced` of the staying validators.

Its result is that of `walkCoreEntrants_spec`.

`core_entry_balance` takes the budget left while an entrant waits, and 0 otherwise.

The core is the validators that stay and the entrants admitted, reordered. -/
theorem computeCoreIndicesFrom_cases {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset) (active : List ValidatorIndex),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      active.Sublist previousSet.core.data.toList ∧
      (∀ index, index ∈ active ↔ index ∈ previousSet.core.data.toList ∧
        ∃ validator, state.validators.data[index.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) ∧
      ((inInactivityLeak state = .ok true ∧ active.eraseDups ≠ [] ∧ after = state ∧
          core = previousSet.core.data.toList.filter (active.eraseDups.contains ·)) ∨
        ∃ (churn budget : Gwei) (entrants staying staying' displaced admitted : List ValidatorIndex)
          (left : Gwei),
          getCoreEntryChurnLimit config state = .ok churn ∧
          budget.toNat = (state.coreEntryBalance pq).toNat + churn.toNat ∧
          (∀ index ∈ entrants, index ∈ candidates ∧ index ∉ active ∧
            ∃ validator, state.validators.data[index.toNat]? = some validator ∧
              validator.exitEpoch = FAR_FUTURE_EPOCH) ∧
          (candidates.Nodup → entrants.Nodup) ∧
          entrants.length ≤ config.CORE_SIZE.toNat ∧
          staying.Perm active.eraseDups ∧
          walkCoreEntrants config state staying [] entrants budget =
            .ok (staying', admitted, left) ∧
          admitted <+: entrants ∧ staying = staying' ++ displaced ∧
          staying'.length + admitted.length ≤ max config.CORE_SIZE.toNat staying.length ∧
          budget.toNat = left.toNat + (admitted.map (effectiveBalanceNat state)).sum +
            2 * (displaced.map (effectiveBalanceNat state)).sum ∧
          (∀ B, (∀ index balance, effectiveBalanceAt state index = .ok balance →
              balance.toNat ≤ B) →
            admitted.length < entrants.length → left.toNat < 3 * B) ∧
          after = { state with coreEntryBalance := fun _ =>
            if admitted.length < entrants.length then left else 0 } ∧
          core.Perm (staying' ++ admitted)) := by
  unfold computeCoreIndicesFrom at computed
  obtain ⟨previousEpoch, previousEpochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previousSet, previousOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨active, activeOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨activeSub, activeMem⟩ := activeKept_spec activeOk
  refine ⟨previousEpoch, previousSet, active, previousEpochOk, previousOk, activeSub, activeMem,
    ?_⟩
  obtain ⟨leak, leakOk, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · rename_i bank
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    have reason : leak = true ∧ active.eraseDups ≠ [] := by
      simpa [List.isEmpty_iff] using bank
    exact .inl ⟨reason.1 ▸ leakOk, reason.2, rfl, rfl⟩
  refine .inr ?_
  obtain ⟨churn, churnOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨budget, budgetOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨nonExiting, nonExitingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨sorted, sortedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨staying, stayingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨staying', admitted, left⟩, walkOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨rfl, rfl⟩ := computed
  have budgetNat := (addChecked_ok_iff.mp (mapError_ok_iff.mp budgetOk)).2
  obtain ⟨entered, displaced, prefixOk, admittedEq, stayingEq, seats, spent, stops, -⟩ :=
    walkCoreEntrants_spec walkOk
  simp only [List.nil_append] at admittedEq
  subst admittedEq
  simp only [List.length_nil, Nat.add_zero] at seats
  set kept := active.eraseDups with keptEq
  have nonExitingSub := nonExiting_sublist nonExitingOk
  have sortedPerm := sortByCoreRank_perm sortedOk
  -- The entrants are the target's validators outside the core.
  set entrants := (sorted.take config.CORE_SIZE.toNat).filter (!kept.contains ·)
  have entrantsIn : ∀ index ∈ entrants, index ∈ candidates ∧ index ∉ active ∧
      ∃ validator, state.validators.data[index.toNat]? = some validator ∧
        validator.exitEpoch = FAR_FUTURE_EPOCH := by
    intro index member
    have outside : index ∉ kept := by
      have := (List.mem_filter.mp member).2
      simpa using this
    have inEligible := sortedPerm.mem_iff.mp (List.mem_of_mem_take (List.mem_filter.mp member).1)
    rcases List.mem_append.mp inEligible with inKept | inRest
    · exact absurd inKept outside
    have inNonExiting := (List.mem_filter.mp inRest).1
    exact ⟨nonExitingSub.subset inNonExiting, fun inActive => outside
      (List.mem_eraseDups.mpr inActive), mem_nonExiting nonExitingOk inNonExiting⟩
  refine ⟨churn, budget, entrants, staying, staying', displaced, admitted, left, churnOk,
    by rw [budgetNat], entrantsIn, fun distinct => ?_, ?_, sortByCoreRank_perm stayingOk,
    walkOk, prefixOk, stayingEq, seats, spent, stops, rfl, sortByCoreRank_perm rankedOk⟩
  · -- The eligible validators repeat none, so neither does the target.
    have eligibleNodup : (kept ++ nonExiting.filter (!kept.contains ·)).Nodup := by
      refine List.nodup_append.mpr ⟨nodup_eraseDups _, (distinct.sublist nonExitingSub).filter _,
        ?_⟩
      intro a inKept b inRest same
      subst same
      have := (List.mem_filter.mp inRest).2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
      simp [inKept] at this
    exact ((sortedPerm.nodup_iff.mpr eligibleNodup).sublist (List.take_sublist _ _)).filter _
  · exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)

/-- `computeCoreIndicesFrom` writes only `coreEntryBalance`.

Each validator of its core is a candidate, or a member of the core it read for the epoch before.

Such a previous core member is in the registry and active at the epoch.

Such a validator need not be a candidate: a slashed core validator stays until its exit epoch.

The core repeats no index when the candidates and the stored sets repeat none. -/
theorem computeCoreIndicesFrom_spec {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    (∃ kept, after = { state with coreEntryBalance := fun _ => kept }) ∧
      (candidates.Nodup → AttestingSetsNodup state → core.Nodup) ∧
      ∀ index ∈ core, index ∈ candidates ∨
        ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset) (validator : Validator),
          liftArith (subChecked epoch 1) = .ok previousEpoch ∧
          getAttestingSet state pq previousEpoch = .ok previousSet ∧
          index ∈ previousSet.core.data.toList ∧
          state.validators.data[index.toNat]? = some validator ∧
          isActiveValidator validator epoch = true := by
  obtain ⟨previousEpoch, previousSet, active, previousEpochOk, previousOk, activeSub, activeMem,
    cases⟩ := computeCoreIndicesFrom_cases computed
  -- A retained member is in the previous core, in the registry and active.
  have retained : ∀ index ∈ active, ∃ (previousEpoch' : Epoch)
      (previousSet' : AttestingSet preset) (validator : Validator),
      liftArith (subChecked epoch 1) = .ok previousEpoch' ∧
      getAttestingSet state pq previousEpoch' = .ok previousSet' ∧
      index ∈ previousSet'.core.data.toList ∧
      state.validators.data[index.toNat]? = some validator ∧
      isActiveValidator validator epoch = true := fun index inActive => by
    obtain ⟨inPrevious, validator, found, isActive⟩ := (activeMem index).mp inActive
    exact ⟨previousEpoch, previousSet, validator, previousEpochOk, previousOk, inPrevious, found,
      isActive⟩
  rcases cases with ⟨-, -, rfl, rfl⟩ |
    ⟨churn, budget, entrants, staying, staying', displaced, admitted, left, -, -, entrantsIn,
      entrantsNodup, -, stayingPerm, -, prefixOk, stayingEq, -, -, -, rfl, corePerm⟩
  · -- During a leak the state is unchanged, and the core is the previous core, filtered.
    refine ⟨⟨after.coreEntryBalance pq, by cases after; rfl⟩, fun _ stored => ?_,
      fun index member => .inr ?_⟩
    · have members := stored _ _ _ previousOk
      exact ((((Base.mergeSort_perm _ _).nodup_iff.mp members).sublist
        (List.sublist_append_left _ _))).filter _
    · have inKept := (List.mem_filter.mp member).2
      simp only [List.contains_iff_mem] at inKept
      exact retained index (List.mem_eraseDups.mp (by simpa using inKept))
  refine ⟨⟨_, rfl⟩, fun distinct _ => ?_, fun index member => ?_⟩
  · -- The staying validators and the entrants admitted repeat no index, and are apart.
    have stayingNodup : staying.Nodup := stayingPerm.nodup_iff.mpr (nodup_eraseDups _)
    have admittedNodup : admitted.Nodup := (entrantsNodup distinct).sublist prefixOk.sublist
    refine corePerm.nodup_iff.mpr (List.nodup_append.mpr ⟨?_, admittedNodup, ?_⟩)
    · exact (stayingEq ▸ stayingNodup).sublist (List.sublist_append_left _ _)
    · intro a inStaying b inAdmitted same
      subst same
      have inActive : a ∈ active := List.mem_eraseDups.mp (stayingPerm.mem_iff.mp
        (stayingEq ▸ List.mem_append_left _ inStaying))
      exact (entrantsIn a (prefixOk.subset inAdmitted)).2.1 inActive
  · rcases List.mem_append.mp (corePerm.mem_iff.mp member) with inStaying | inAdmitted
    · have inActive : index ∈ active := List.mem_eraseDups.mp (stayingPerm.mem_iff.mp
        (stayingEq ▸ List.mem_append_left _ inStaying))
      exact .inr (retained index inActive)
    · exact .inl (entrantsIn index (prefixOk.subset inAdmitted)).1

/-- Each core member that `computeCoreIndicesFrom` returns was in the previous core or has no exit.

It admits only candidates that are not exiting. -/
theorem computeCoreIndicesFrom_entrant_unexited {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      ∀ index ∈ core, index ∈ previousSet.core.data.toList ∨
        ∃ validator, state.validators.data[index.toNat]? = some validator ∧
          validator.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨previousEpoch, previousSet, active, previousEpochOk, previousOk, activeSub, -, cases⟩ :=
    computeCoreIndicesFrom_cases computed
  refine ⟨previousEpoch, previousSet, previousEpochOk, previousOk, ?_⟩
  rcases cases with ⟨-, -, -, rfl⟩ |
    ⟨-, -, entrants, staying, staying', displaced, admitted, -, -, -, entrantsIn, -, -,
      stayingPerm, -, prefixOk, stayingEq, -, -, -, -, corePerm⟩
  · -- During a leak the core is the previous core, filtered.
    exact fun index member => .inl (List.mem_filter.mp member).1
  intro index member
  rcases List.mem_append.mp (corePerm.mem_iff.mp member) with inStaying | inAdmitted
  · -- A validator that stays was an active member of the previous core.
    have inActive : index ∈ active := List.mem_eraseDups.mp (stayingPerm.mem_iff.mp
      (stayingEq ▸ List.mem_append_left _ inStaying))
    exact .inl (activeSub.subset inActive)
  · exact .inr (entrantsIn index (prefixOk.subset inAdmitted)).2.2

/-- `computeCoreIndicesFrom` reads the set of the epoch before.

Its core has at most `CORE_SIZE` validators, or as many as the core of that set.

When every effective balance it reads is at most `B`, its budget stays below `3 * B`, or 0.

It is 0, or less than the cost of an entrant that waits, and during a leak it is unchanged.
-/
theorem computeCoreIndicesFrom_bounds {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      core.length ≤ max config.CORE_SIZE.toNat previousSet.core.data.size ∧
      ∀ B, (∀ index balance, effectiveBalanceAt state index = .ok balance →
          balance.toNat ≤ B) →
        ((state.coreEntryBalance pq).toNat < 3 * B ∨ (state.coreEntryBalance pq).toNat = 0) →
        (after.coreEntryBalance pq).toNat < 3 * B ∨ (after.coreEntryBalance pq).toNat = 0 := by
  obtain ⟨previousEpoch, previousSet, active, previousEpochOk, previousOk, activeSub, -, cases⟩ :=
    computeCoreIndicesFrom_cases computed
  refine ⟨previousEpoch, previousSet, previousEpochOk, previousOk, ?_⟩
  have keptLength : active.eraseDups.length ≤ previousSet.core.data.size := by
    have sub : ∀ x ∈ active.eraseDups, x ∈ previousSet.core.data.toList := fun x member =>
      activeSub.subset (List.mem_eraseDups.mp member)
    simpa using ((nodup_eraseDups _).subperm sub).length_le
  rcases cases with ⟨-, -, rfl, rfl⟩ |
    ⟨churn, budget, entrants, staying, staying', displaced, admitted, left, -, -, -, -, -,
      stayingPerm, -, -, -, seats, -, stops, rfl, corePerm⟩
  · exact ⟨Nat.le_trans (List.length_filter_le _ _) (by simpa using Nat.le_max_right _ _),
      fun _ _ carried => carried⟩
  refine ⟨?_, fun B bounded _ => ?_⟩
  · rw [corePerm.length_eq, List.length_append]
    rw [stayingPerm.length_eq] at seats
    exact Nat.le_trans seats (by omega)
  · show (if admitted.length < entrants.length then left else 0 : Gwei).toNat < 3 * B ∨
      (if admitted.length < entrants.length then left else 0 : Gwei).toNat = 0
    split
    · exact .inl (stops B bounded ‹_›)
    · exact .inr rfl

/-- The update reads the candidates once.

The core update writes only `core_entry_balance`, so the second read gives the first. -/
theorem processAttestingSetUpdate_eq {state : BeaconState preset fork} {pq : .pq ≤ fork} :
    processAttestingSetUpdate config state pq = (do
      let epoch ← liftArith do
        addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1
      let candidates ← getAttestingCandidates state epoch
      let (state, core) ← computeCoreIndicesFrom config state pq epoch candidates
      let attestingSet ← computeAttestingSet config state epoch core candidates
      let attestingSets ← writeCircular (n := preset.ATTESTING_SET_EPOCHS)
        (state.attestingSets pq) epoch attestingSet
      return { state with attestingSets := fun _ => attestingSets }) := by
  unfold processAttestingSetUpdate computeCoreIndicesAndUpdateChurn
  simp only [bind, Except.bind]
  split
  · rfl
  rename_i epoch _
  cases candidatesOk : getAttestingCandidates state epoch with
  | error => rfl
  | ok candidates =>
    simp only
    cases coreOk : computeCoreIndicesFrom config state pq epoch candidates with
    | error => rfl
    | ok pair =>
      obtain ⟨middle, core⟩ := pair
      obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
      simp only
      rw [show getAttestingCandidates { state with coreEntryBalance := fun _ => kept } epoch =
        getAttestingCandidates state epoch from rfl, candidatesOk]

/-! ## The entry budget

At spec b46f3d41e every entrant is charged to the entry budget.

That holds for an entrant into a free seat and for one in place of the lowest-balance validator.

`admitEntrants_budget` gives the trace of the entry loop: what it admits, in order, and its stop.

`updateCore_budget` gives the reads of `updateCore` and the budget it starts the loop with.

During an inactivity leak nothing enters, and `core_entry_balance` gains what left.

Since spec 56c37e91b it gains at most up to `MAX_EFFECTIVE_BALANCE_ELECTRA`.

The bound over a window of updates, and the weak subjectivity period it gives, are R4's.
-/

/-- The sum of the second components of a list of pairs, on natural numbers. -/
def coreBalanceSum (entered : List (ValidatorIndex × Gwei)) : Nat :=
  (entered.map (·.2.toNat)).sum

/-- A run of successful admission steps of the entry loop.

`AdmitSteps config state epoch core budget entered reached remaining` admits `entered` in order.

It takes the core from `core` to `reached`, and the budget from `budget` to `remaining`.

Each step checks `canEnterCore` and a balance within the budget left.

It then enters the core and subtracts the balance, as `admitEntrants` does for an admitted entrant.
-/
inductive AdmitSteps (config : Config) (state : BeaconState preset fork) (epoch : Epoch) :
    List ValidatorIndex → Gwei → List (ValidatorIndex × Gwei) → List ValidatorIndex → Gwei → Prop
  | nil (core : List ValidatorIndex) (budget : Gwei) :
      AdmitSteps config state epoch core budget [] core budget
  | cons {core next reached : List ValidatorIndex} {budget remaining balance : Gwei}
      {index : ValidatorIndex} {rest : List (ValidatorIndex × Gwei)}
      (admitted : canEnterCore config state epoch core index = .ok true)
      (balanceOk : effectiveBalanceAt state index = .ok balance)
      (fits : balance.toNat ≤ budget.toNat)
      (entered : enterCore config state epoch core index = .ok next)
      (steps : AdmitSteps config state epoch next (budget - balance) rest reached remaining) :
      AdmitSteps config state epoch core budget ((index, balance) :: rest) reached remaining

/-- Admission steps spend exactly the balances they admit. -/
theorem AdmitSteps.budget_eq {state : BeaconState preset fork}
    {core reached : List ValidatorIndex} {budget remaining : Gwei}
    {entered : List (ValidatorIndex × Gwei)}
    (steps : AdmitSteps config state epoch core budget entered reached remaining) :
    remaining.toNat + (entered.map (·.2.toNat)).sum = budget.toNat := by
  induction steps with
  | nil => simp
  | cons _ _ fits _ _ ih =>
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits)] at ih
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Every member of the core that admission steps reach was in the starting core, or admitted. -/
theorem AdmitSteps.members {state : BeaconState preset fork}
    {core reached : List ValidatorIndex} {budget remaining : Gwei}
    {entered : List (ValidatorIndex × Gwei)}
    (steps : AdmitSteps config state epoch core budget entered reached remaining) :
    ∀ index ∈ reached, index ∈ core ∨ ∃ p ∈ entered, p.1 = index := by
  induction steps with
  | nil => exact fun index member => .inl member
  | @cons core next reached budget remaining balance index rest _ _ _ entered _ ih =>
    intro i member
    rcases ih i member with old | ⟨p, inRest, rfl⟩
    · rcases enterCore_eq entered with ⟨-, rfl⟩ | ⟨-, lowest, -, rfl⟩
      · rcases List.mem_insert_iff.mp old with rfl | old
        · exact .inr ⟨(i, balance), List.mem_cons_self .., rfl⟩
        · exact .inl old
      · rcases List.mem_insert_iff.mp old with rfl | old
        · exact .inr ⟨(i, balance), List.mem_cons_self .., rfl⟩
        · exact .inl (List.mem_of_mem_erase old)
    · exact .inr ⟨p, List.mem_cons_of_mem _ inRest, rfl⟩

/-- The trace of the entry loop.

It admits a prefix `entered` of the entrants, by successful admission steps (`AdmitSteps`).

Those steps take its core and budget to `reached` and `remaining`.

It returns `reached`, and stops in one of three ways, at the first entrant it does not admit:
- the entrants run out, and it keeps 0;
- that entrant cannot enter `reached` (`break`), and it keeps 0;
- that entrant can enter `reached`, but its balance exceeds `remaining`; it keeps `remaining`. -/
theorem admitEntrants_budget {state : BeaconState preset fork} :
    ∀ {core entrants core' : List ValidatorIndex} {budget kept : Gwei},
      admitEntrants config state epoch core entrants budget = .ok (core', kept) →
      ∃ (entered : List (ValidatorIndex × Gwei)) (remaining : Gwei),
        entered.map (·.1) = entrants.take entered.length ∧
        AdmitSteps config state epoch core budget entered core' remaining ∧
        ((entered.length = entrants.length ∧ kept = 0) ∨
          (∃ head, entrants[entered.length]? = some head ∧
            canEnterCore config state epoch core' head = .ok false ∧ kept = 0) ∨
          (∃ head balance, entrants[entered.length]? = some head ∧
            canEnterCore config state epoch core' head = .ok true ∧
            effectiveBalanceAt state head = .ok balance ∧
            remaining.toNat < balance.toNat ∧ kept = remaining))
  | core, [], core', budget, kept, computed => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨[], budget, rfl, .nil core budget, .inl ⟨rfl, rfl⟩⟩
  | core, index :: rest, core', budget, kept, computed => by
    simp only [admitEntrants, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i admitted admittedOk
    split at computed
    · -- The entrant cannot enter the core: the loop breaks and keeps 0.
      rename_i blocked
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      have no : admitted = false := by simpa using blocked
      exact ⟨[], budget, rfl, .nil core budget, .inr (.inl ⟨index, rfl, no ▸ admittedOk, rfl⟩)⟩
    rename_i allowed
    have yes : admitted = true := by simpa using allowed
    subst yes
    split at computed
    · cases computed
    rename_i balance balanceOk
    split at computed
    · -- The entrant waits, and the loop keeps the whole budget, which is below its balance.
      rename_i waits
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      exact ⟨[], budget, rfl, .nil core budget, .inr (.inr ⟨index, balance, rfl, admittedOk,
        balanceOk, UInt64.lt_iff_toNat_lt.mp waits, rfl⟩)⟩
    rename_i fits
    split at computed
    · cases computed
    rename_i next nextOk
    -- The entrant enters, and the rest of the loop runs on what is left of the budget.
    have le : balance.toNat ≤ budget.toNat :=
      Nat.le_of_not_lt fun lt => fits (UInt64.lt_iff_toNat_lt.mpr lt)
    obtain ⟨more, remaining, morePrefix, moreSteps, stop⟩ := admitEntrants_budget computed
    refine ⟨(index, balance) :: more, remaining, by simp [morePrefix],
      .cons admittedOk balanceOk le nextOk moreSteps, ?_⟩
    simp only [List.length_cons, List.getElem?_cons_succ]
    rcases stop with ⟨length, zero⟩ | blocked | waits
    · exact .inl ⟨by omega, zero⟩
    · exact .inr (.inl blocked)
    · exact .inr (.inr waits)

/-- What the entry loop admits, plus the budget it keeps, is at most its budget.

Every member of the core it returns was in the core it starts from, or was admitted. -/
theorem admitEntrants_le {state : BeaconState preset fork}
    {core entrants core' : List ValidatorIndex} {budget kept : Gwei}
    (computed : admitEntrants config state epoch core entrants budget = .ok (core', kept)) :
    ∃ entered : List (ValidatorIndex × Gwei),
      (∀ index ∈ core', index ∈ core ∨ ∃ p ∈ entered, p.1 = index) ∧
      kept.toNat + coreBalanceSum entered ≤ budget.toNat := by
  obtain ⟨entered, remaining, -, steps, stop⟩ := admitEntrants_budget computed
  have spent := steps.budget_eq
  refine ⟨entered, steps.members, ?_⟩
  unfold coreBalanceSum
  rcases stop with ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩
  · simp only [show (0 : Gwei).toNat = 0 from rfl]
    omega
  · simp only [show (0 : Gwei).toNat = 0 from rfl]
    omega
  · omega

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

/-- The reads of one `updateCore`, and the budget it starts the entry loop with.

It reads the previous epoch and the set stored for it.

`kept` is the previous core cut to the candidates.

`left` lists the core validators that are no longer candidates, with their effective balances.

PQ `update_core` at bc90a2e25 tests the leak and the retained core:
- During a leak with a nonempty `kept`, nothing enters and `coreEntryBalance` gains what left.
  Since spec 56c37e91b the gain stops at `MAX_EFFECTIVE_BALANCE_ELECTRA`;
- Otherwise the entry loop runs on the entrants and writes the budget it keeps.
  It starts from the old `coreEntryBalance`, plus the churn, plus what left. -/
theorem updateCore_budget {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : updateCore config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset)
      (left : List (ValidatorIndex × Gwei)),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      left.map (·.1) = (previousSet.core.data.toList.filter
        (!((previousSet.core.data.toList.filter (candidates.contains ·)).eraseDups).contains ·)
        ).eraseDups ∧
      (∀ p ∈ left, effectiveBalanceAt state p.1 = .ok p.2) ∧
      (((inInactivityLeak state = .ok true ∧
          (previousSet.core.data.toList.filter (candidates.contains ·)).eraseDups ≠ []) ∧
          core = ((previousSet.core.data.toList.filter (candidates.contains ·)).eraseDups
            ).mergeSort ∧
          (after.coreEntryBalance pq).toNat =
            min ((state.coreEntryBalance pq).toNat + coreBalanceSum left)
              preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ∨
        ((inInactivityLeak state = .ok false ∨
          (previousSet.core.data.toList.filter (candidates.contains ·)).eraseDups = []) ∧
          ∃ (churn budget : Gwei) (entrants admitted : List ValidatorIndex),
            getCoreEntryChurnLimitBeforeDrift config state = .ok churn ∧
            budget.toNat = (state.coreEntryBalance pq).toNat + churn.toNat + coreBalanceSum left ∧
            getCoreEntrants state epoch ((previousSet.core.data.toList.filter
              (candidates.contains ·)).eraseDups) candidates = .ok entrants ∧
            admitEntrants config state epoch ((previousSet.core.data.toList.filter
              (candidates.contains ·)).eraseDups) entrants budget =
              .ok (admitted, after.coreEntryBalance pq) ∧
            core = admitted.mergeSort)) := by
  unfold updateCore at computed
  obtain ⟨previousEpoch, previousEpochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨set, setOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨departed, departedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨left, names, leftValid, departedSum⟩ := foldlM_effectiveBalance_ok departedOk
  simp only [Nat.zero_add, show (0 : Gwei).toNat = 0 from rfl] at departedSum
  obtain ⟨leak, leakOk, computed⟩ := bind_ok_iff.mp computed
  refine ⟨previousEpoch, set, left, previousEpochOk, setOk, names, leftValid, ?_⟩
  split at computed
  swap
  · rename_i refill
    -- Either there is no leak or no retained validator occupies a seat.
    have reason : inInactivityLeak state = .ok false ∨
        (set.core.data.toList.filter (candidates.contains ·)).eraseDups = [] := by
      cases leak <;> simp_all
    obtain ⟨churn, churnOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨withChurn, withChurnOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨budget, budgetOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨entrants, entrantsOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨⟨admitted, kept⟩, pairOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    unfold liftArith Except.mapError at withChurnOk budgetOk
    split at withChurnOk
    · cases withChurnOk
    rename_i withChurnValue withChurnValueOk
    cases withChurnOk
    split at budgetOk
    · cases budgetOk
    rename_i budgetValue budgetValueOk
    cases budgetOk
    have first := (addChecked_ok_iff.mp withChurnValueOk).2
    have second := (addChecked_ok_iff.mp budgetValueOk).2
    exact .inr ⟨reason, churn, budget, entrants, admitted, churnOk, by omega, entrantsOk,
      pairOk, Base.mergeSort_eq _ _⟩
  · rename_i bank
    -- The no-entry branch needs both a leak and at least one retained validator.
    have reason : inInactivityLeak state = .ok true ∧
        (set.core.data.toList.filter (candidates.contains ·)).eraseDups ≠ [] := by
      cases leak <;> simp_all
    obtain ⟨kept, keptOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    unfold liftArith Except.mapError at keptOk
    split at keptOk
    · cases keptOk
    rename_i value valueOk
    obtain rfl := Except.ok.inj keptOk
    refine .inl ⟨reason, Base.mergeSort_eq _ _, ?_⟩
    have sum := (addChecked_ok_iff.mp valueOk).2
    show (if value ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA then value
      else preset.MAX_EFFECTIVE_BALANCE_ELECTRA).toNat = _
    by_cases le : value ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA
    · have := UInt64.le_iff_toNat_le.mp le
      simp only [le, ↓reduceIte]
      omega
    · have := UInt64.not_le.mp le
      have := UInt64.lt_iff_toNat_lt.mp this
      simp only [le, ↓reduceIte]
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
theorem computeOrbitIndices_spec {state : BeaconState preset fork} {epoch : Epoch}
    {pool orbit : List ValidatorIndex}
    (computed : computeOrbitIndices config state epoch pool = .ok orbit) :
    (∀ index ∈ orbit, index ∈ pool) ∧ (pool.Nodup → orbit.Nodup) := by
  unfold computeOrbitIndices at computed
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
  · obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem ((Base.mergeSort_perm _ _).mem_iff.mp member)
    obtain ⟨position, -, read⟩ := draw k lt
    exact List.mem_of_getElem? read
  · apply (Base.mergeSort_perm _ _).nodup_iff.mpr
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
    -- The shuffle succeeded, so the count fits `2^40` unless the preset has no round.
    have fits : preset.SHUFFLE_ROUND_COUNT = 0 ∨ count.toNat ≤ 2 ^ 40 := by
      by_contra outside
      obtain ⟨shuffles, large⟩ := not_or.mp outside
      rw [computeShuffledIndex_of_large (below j jLt) shuffles (Nat.lt_of_not_le large)] at firstOk
      cases firstOk
    -- It also succeeds only with at most 256 rounds.
    have rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 := by
      by_contra large
      simp [computeShuffledIndex, below j jLt, fits, large] at firstOk
    rw [computeShuffledIndex_eq (below j jLt) fits rounds, Except.ok.injEq] at firstOk
    rw [computeShuffledIndex_eq (below k kLt) fits rounds, Except.ok.injEq] at secondOk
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

/-- The attesting set of a core holds the core and candidates outside it.

It repeats none when the core and the candidates repeat none. -/
theorem computeAttestingSet_spec {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {attestingSet : AttestingSet preset}
    (computed : computeAttestingSet config state epoch core candidates = .ok attestingSet) :
    attestingSet.epoch = epoch ∧
      (∀ index ∈ attestingSet.members, index ∈ core ∨ index ∈ candidates) ∧
      (core.Nodup → candidates.Nodup → attestingSet.members.Nodup) := by
  unfold computeAttestingSet at computed
  obtain ⟨orbit, orbitOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedCore, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedOrbit, storedOrbitOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨fromPool, orbitNodup⟩ := computeOrbitIndices_spec orbitOk
  have members : (AttestingSet.members ⟨epoch, storedCore, storedOrbit, count⟩).Perm
      (core ++ orbit) := by
    simp only [AttestingSet.members_eq_mergeSort]
    rw [toAttestingSetIndices_ok coreOk, toAttestingSetIndices_ok storedOrbitOk]
    exact List.mergeSort_perm _ _
  refine ⟨rfl, fun index member => ?_, fun coreNodup candidatesNodup => ?_⟩
  · rcases List.mem_append.mp (members.mem_iff.mp member) with fromCore | fromOrbit
    · exact .inl fromCore
    · exact .inr (List.mem_filter.mp (fromPool index fromOrbit)).1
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

The set repeats no member when the stored sets repeat none.

Every other read of the ring returns what it returned before. -/
theorem processAttestingSetUpdate_spec {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after) :
    after.validators = state.validators ∧ after.forkVersions = state.forkVersions ∧
      ∃ (epoch : Epoch) (written : AttestingSet preset),
        (∀ index ∈ written.members, ∃ validator,
          state.validators.data[index.toNat]? = some validator ∧
            isActiveValidator validator epoch = true) ∧
        (AttestingSetsNodup state → written.members.Nodup) ∧
        ∀ (late : .pq ≤ fork) (read : Epoch) (attestingSet : AttestingSet preset),
          getAttestingSet after late read = .ok attestingSet →
            (read = epoch ∧ attestingSet = written) ∨
              getAttestingSet state late read = .ok attestingSet := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, coreNodup, coreInside⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨candidatesNodup, active⟩ := getAttestingCandidates_spec candidatesOk
  obtain ⟨writtenEpoch, writtenInside, writtenNodup⟩ := computeAttestingSet_spec writtenOk
  refine ⟨rfl, rfl, epoch, written, fun index member => ?_,
    fun stored => writtenNodup (coreNodup candidatesNodup stored) candidatesNodup, ?_⟩
  · -- A member is a candidate, or a core validator that stays while active.
    rcases writtenInside index member with inCore | inCandidates
    · rcases coreInside index inCore with inCandidates | stays
      · obtain ⟨validator, found, isActive, -⟩ := active index inCandidates
        exact ⟨validator, found, isActive⟩
      · obtain ⟨-, -, validator, -, -, -, found, isActive⟩ := stays
        exact ⟨validator, found, isActive⟩
    · obtain ⟨validator, found, isActive, -⟩ := active index inCandidates
      exact ⟨validator, found, isActive⟩
  intro late read attestingSet readOk
  unfold getAttestingSet at readOk ⊢
  dsimp only at readOk ⊢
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
  · exact writtenNodup nodup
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

/-- The mainnet parameters fit: `7168 + 1024 ≤ 16384`. -/
theorem attestingSetFits_mainnet : AttestingSetFits Preset.mainnet Config.mainnet := by decide

/-- The minimal parameters fit: `7168 + 1024 ≤ 16384`. -/
theorem attestingSetFits_minimal : AttestingSetFits Preset.minimal Config.minimal := by decide

end EthLib.Consensus
