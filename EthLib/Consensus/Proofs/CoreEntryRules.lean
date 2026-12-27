module

public import EthLib.Consensus.Proofs.CoreDisplacementOrder

/-!
# Proofs: who gets a core seat, and who keeps one

`compute_core_indices_and_update_churn` (izar/beacon-chain.md) walks the entrants in rank order.

It stops at the first entrant that the budget cannot pay for.

The theorems say who may enter first, who keeps a seat, and when a validator waits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- A validator that the update can seat: a retained member, or a candidate that is not exiting.

The specification collects these validators in the set `eligible`. -/
def CoreEligible (state : BeaconState preset fork) (candidates retained : List ValidatorIndex)
    (index : ValidatorIndex) : Prop :=
  index ∈ retained ∨ index ∈ candidates ∧ ∃ validator,
    state.validators.data[index.toNat]? = some validator ∧ validator.exitEpoch = FAR_FUTURE_EPOCH

/-- Where the entry walk stops.

It admits the entrants before some point of the list, and nobody after it.

A member leaves only when the seats are full after the walk.

The budget left is below the cost of the next entrant, when there is one. -/
theorem walkCoreEntrants_settles {state : BeaconState preset fork} :
    -- The walk starts from the members `staying` and the validators `admitted` so far.
    ∀ {staying admitted entrants : List ValidatorIndex} {budget : Gwei}
      {staying' admitted' : List ValidatorIndex} {left : Gwei},
      -- The walk returns the members that stay, the validators admitted and the budget left.
      walkCoreEntrants config state staying admitted entrants budget =
        .ok (staying', admitted', left) →
      -- It admits the entrants `entered`, and `waiting` are those after them.
      ∃ entered waiting, entrants = entered ++ waiting ∧ admitted' = admitted ++ entered ∧
        -- A member leaves only when the seats are full after the walk.
        (staying' = staying ∨ config.CORE_SIZE.toNat ≤ staying'.length + admitted'.length) ∧
        -- Full seats stay full.
        (config.CORE_SIZE.toNat ≤ staying.length + admitted.length →
          config.CORE_SIZE.toNat ≤ staying'.length + admitted'.length) ∧
        -- The budget left is below the cost of the next entrant.
        ∀ next later, waiting = next :: later → ∃ balance cost,
          effectiveBalanceAt state next = .ok balance ∧
          coreEntrantCost state staying'
            (decide (config.CORE_SIZE.toNat ≤ staying'.length + admitted'.length)) balance =
              .ok cost ∧ left < cost
  | staying, admitted, [], budget, staying', admitted', left, computed => by
    simp only [walkCoreEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl, rfl⟩ := computed
    exact ⟨[], [], rfl, by simp, .inl rfl, id, fun _ _ none => by cases none⟩
  | staying, admitted, index :: rest, budget, staying', admitted', left, computed => by
    unfold walkCoreEntrants at computed
    obtain ⟨balance, balanceOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨cost, costOk, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · -- The entrant waits, and the walk returns its inputs.
      rename_i waits
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl, rfl⟩ := computed
      refine ⟨[], index :: rest, rfl, by simp, .inl rfl, id, fun next later same => ?_⟩
      cases same
      exact ⟨balance, cost, balanceOk, costOk, waits⟩
    · -- The entrant enters.
      obtain ⟨entered, waiting, split, admittedEq, kept, full, stop⟩ :=
        walkCoreEntrants_settles computed
      refine ⟨index :: entered, waiting, by simp [split], by simp [admittedEq], ?_, ?_, stop⟩
      · cases displaces : decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length)
        · -- It takes a free seat.
          simpa [displaces] using kept
        · -- It takes a member's seat, so the seats were full and stay full.
          obtain ⟨front, lowest, rfl, -⟩ := (coreEntrantCost_ok costOk).2 displaces
          refine .inr (full ?_)
          have seats := of_decide_eq_true displaces
          rw [ite_eq_left displaces, List.dropLast_concat]
          simp only [List.length_append, List.length_singleton] at seats ⊢
          omega
      · intro seats
        have displaces : decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length) =
            true := by simpa using seats
        obtain ⟨front, lowest, rfl, -⟩ := (coreEntrantCost_ok costOk).2 displaces
        refine full ?_
        rw [ite_eq_left displaces, List.dropLast_concat]
        simp only [List.length_append, List.length_singleton] at seats ⊢
        omega

variable {state after : BeaconState preset fork} {pq : .pq ≤ fork} {epoch : Epoch}
  {candidates core retained : List ValidatorIndex}

/-- One successful update, unfolded.

Either a leak freezes a core that keeps members, or the update ranks and walks. -/
private theorem update_view
    -- The candidates of the epoch.
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    -- The update gives the epoch the core `core`.
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    -- `retained` holds the members of the previous core that are active in the epoch.
    (retainedOk : coreRetained state pq epoch = .ok retained) :
    -- The retained core repeats no member.
    retained.Nodup ∧
      -- In a leak, a core that keeps members admits nobody.
      ((inInactivityLeak state = .ok true ∧ retained ≠ [] ∧ after = state ∧
          (∀ v, v ∈ core ↔ v ∈ retained)) ∨
        -- Otherwise the update ranks the eligible validators and walks the entrants.
        (inInactivityLeak state = .ok false ∨ retained = []) ∧
        ∃ (churn left : Gwei) (sorted staying staying' displaced admitted waiting :
            List ValidatorIndex),
          getCoreEntryChurnLimit config state = .ok churn ∧
          -- `sorted` lists the eligible validators in rank order.
          sorted.Nodup ∧ sorted.Pairwise (RankLt (readRank state epoch)) ∧
          (∀ x ∈ sorted, getCoreRank state epoch x = .ok (readRank state epoch x)) ∧
          (∀ x, x ∈ sorted ↔ CoreEligible state candidates retained x) ∧
          -- `staying` lists the retained members in rank order, and the walk drops `displaced`.
          staying.Perm retained ∧ staying.Pairwise (RankLt (readRank state epoch)) ∧
          staying = staying' ++ displaced ∧ displaced.length ≤ admitted.length ∧
          -- The entrants of the target are those admitted, then those that wait.
          (sorted.take config.CORE_SIZE.toNat).filter (!retained.contains ·) =
            admitted ++ waiting ∧
          core.Perm (staying' ++ admitted) ∧
          -- A member is displaced only from a full core.
          (displaced = [] ∨ config.CORE_SIZE.toNat ≤ core.length) ∧
          core.length ≤ max config.CORE_SIZE.toNat retained.length ∧
          -- No member of the target leaves.
          (∀ v ∈ retained, v ∉ core → v ∉ sorted.take config.CORE_SIZE.toNat) ∧
          -- The budget pays for each entry once and for each displacement twice.
          (state.coreEntryBalance pq).toNat + churn.toNat =
            left.toNat + (admitted.map (effectiveBalanceNat state)).sum +
              2 * (displaced.map (effectiveBalanceNat state)).sum ∧
          (waiting ≠ [] → after.coreEntryBalance pq = left) ∧
          -- The budget left is below the cost of the first validator that waits.
          ∀ next later, waiting = next :: later → ∃ balance cost,
            effectiveBalanceAt state next = .ok balance ∧
            coreEntrantCost state staying' (decide (config.CORE_SIZE.toNat ≤ core.length))
              balance = .ok cost ∧ left < cost) := by
  obtain ⟨candidatesNodup, -⟩ := getAttestingCandidates_spec candidatesOk
  obtain ⟨previousEpoch, previousSet, active, epochOk, setOk, -, activeMem, cases⟩ :=
    computeCoreIndicesFrom_ranked computed
  -- `coreRetained` reads the same previous core and keeps the same members.
  have same : retained.Nodup ∧ ∀ v, v ∈ retained ↔ v ∈ active.eraseDups := by
    unfold coreRetained at retainedOk
    obtain ⟨epoch', epochOk', retainedOk⟩ := bind_ok_iff.mp retainedOk
    rw [epochOk] at epochOk'
    cases Except.ok.inj epochOk'
    obtain ⟨set', setOk', retainedOk⟩ := bind_ok_iff.mp retainedOk
    rw [setOk] at setOk'
    cases Except.ok.inj setOk'
    obtain ⟨read, readOk, retainedOk⟩ := bind_ok_iff.mp retainedOk
    simp only [pure, Except.pure, Except.ok.injEq] at retainedOk
    subst retainedOk
    refine ⟨nodup_eraseDups _, fun v => ?_⟩
    simp only [List.mem_eraseDups, activeMem, (activeKept_spec readOk).2]
  obtain ⟨distinct, same⟩ := same
  have perm : active.eraseDups.Perm retained :=
    (List.perm_ext_iff_of_nodup (nodup_eraseDups _) distinct).mpr fun v => (same v).symm
  have nil_iff : active.eraseDups = [] ↔ retained = [] :=
    ⟨fun empty => (empty ▸ perm).nil_eq.symm, fun empty => (empty ▸ perm).eq_nil⟩
  refine ⟨distinct, ?_⟩
  rcases cases with ⟨leak, some, rfl, rfl⟩ |
    ⟨ranked, churn, budget, nonExiting, sorted, staying, staying', admitted, left, churnOk,
      budgetNat, nonExitingSub, far, candidatesIn, sortedOk, stayingOk, walkOk, rfl, coreOk⟩
  · refine .inl ⟨leak, fun empty => some (nil_iff.mpr empty), rfl, fun v => ?_⟩
    rw [List.mem_filter, List.contains_iff_mem, same]
    exact ⟨And.right, fun kept =>
      ⟨((activeMem v).mp (List.mem_eraseDups.mp kept)).1, kept⟩⟩
  have sortedPerm := sortByCoreRank_perm sortedOk
  have stayingPerm := sortByCoreRank_perm stayingOk
  have corePerm := sortByCoreRank_perm coreOk
  have eligibleNodup :
      (active.eraseDups ++ nonExiting.filter (!active.eraseDups.contains ·)).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_eraseDups _,
      (candidatesNodup.sublist nonExitingSub).filter _, ?_⟩
    intro a inKept b inRest equal
    subst equal
    simpa [inKept] using (List.mem_filter.mp inRest).2
  have contains : ∀ v, active.eraseDups.contains v = retained.contains v := fun v => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, same]
  simp only [contains] at walkOk ⊢
  obtain ⟨entered, displaced, -, admittedEq, stayingEq, seats, spent, -, pops⟩ :=
    walkCoreEntrants_spec walkOk
  obtain ⟨entered', waiting, entrantsEq, admittedEq', kept, -, stop⟩ :=
    walkCoreEntrants_settles walkOk
  simp only [List.nil_append] at admittedEq admittedEq'
  subst admittedEq
  subst admittedEq'
  have coreLength : core.length = staying'.length + admitted.length := by
    rw [corePerm.length_eq, List.length_append]
  have stayingPerm' := stayingPerm.trans perm
  refine .inr ⟨ranked.imp_right nil_iff.mp, churn, left, sorted, staying, staying', displaced,
    admitted, waiting, churnOk, sortedPerm.nodup_iff.mpr eligibleNodup,
    sortByCoreRank_pairwise eligibleNodup sortedOk,
    fun x member => ranks_of_sortByCoreRank sortedOk x (sortedPerm.mem_iff.mp member),
    fun x => ?_, stayingPerm', sortByCoreRank_pairwise (nodup_eraseDups _) stayingOk, stayingEq,
    pops, entrantsEq, corePerm, ?_, ?_, ?_, by omega, ?_, by simpa only [coreLength] using stop⟩
  · rw [sortedPerm.mem_iff, List.mem_append, List.mem_filter, ← same]
    constructor
    · rintro (early | ⟨late, -⟩)
      · exact .inl early
      · exact .inr ⟨nonExitingSub.subset late, far x late⟩
    · rintro (early | ⟨candidate, open'⟩)
      · exact .inl early
      · by_cases early : x ∈ retained
        · exact .inl early
        · exact .inr ⟨candidatesIn x candidate open', by simpa [same] using early⟩
  · rcases kept with whole | full
    · left
      have := congrArg List.length stayingEq
      rw [whole, List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    · exact .inr (coreLength ▸ full)
  · rw [coreLength, ← stayingPerm'.length_eq]
    simpa using seats
  · -- The members in the target come first among those that stay, so the walk never reaches one.
    set target := sorted.take config.CORE_SIZE.toNat with targetEq
    have sortedNodup : sorted.Nodup := sortedPerm.nodup_iff.mpr eligibleNodup
    have targetNodup : target.Nodup := sortedNodup.sublist (List.take_sublist _ _)
    have stayingNodup : staying.Nodup := stayingPerm'.nodup_iff.mpr distinct
    have sortedOrder := sortByCoreRank_pairwise eligibleNodup sortedOk
    have topFirst : staying.Pairwise (fun a b => b ∈ target → a ∈ target) :=
      (sortByCoreRank_pairwise (nodup_eraseDups _) stayingOk).imp_of_mem
        fun {a b} member _ before inTarget => mem_take_of_rankLt sortedOrder inTarget
          (sortedPerm.mem_iff.mpr (List.mem_append_left _ (stayingPerm.mem_iff.mp member))) before
    have shared : staying.countP (fun x => decide (x ∈ target)) =
        (target.filter (retained.contains ·)).length := by
      rw [List.countP_eq_length_filter]
      refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (stayingNodup.filter _)
        (targetNodup.filter _)).mpr fun x => ?_)
      simp only [List.mem_filter, decide_eq_true_eq, List.contains_iff_mem, stayingPerm'.mem_iff]
      exact And.comm
    have fits : staying.countP (fun x => decide (x ∈ target)) +
        ([] : List ValidatorIndex).length + (target.filter (!retained.contains ·)).length ≤
          config.CORE_SIZE.toNat := by
      have parts : target.length = (target.filter (retained.contains ·)).length +
          (target.filter (!retained.contains ·)).length := List.length_eq_length_filter_add _
      have short : target.length ≤ config.CORE_SIZE.toNat := List.length_take_le _ _
      rw [shared, List.length_nil]
      omega
    intro v held gone
    exact walkCoreEntrants_displaced_outside target walkOk topFirst fits v
      (stayingPerm'.mem_iff.mpr held)
      fun early => gone (corePerm.mem_iff.mpr (List.mem_append_left _ early))
  · intro some
    refine ite_eq_left ?_
    rw [entrantsEq, List.length_append]
    have := List.length_pos_iff.mpr some
    omega

/-- **No overtaking.** An admitted validator ranks before every eligible one left out.

Those left out are the candidates that did not enter and the members that lost their seats.

So it weighs at least as much, in the update's input state.

A client that passes over an entrant it cannot pay for, and admits a cheaper one, breaks this. -/
theorem coreUpdate_waiting_rankLt
    -- The candidates of the epoch.
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    -- The update gives the epoch the core `core`.
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    -- `retained` holds the members of the previous core that are active in the epoch.
    (retainedOk : coreRetained state pq epoch = .ok retained)
    {entrant waiter : ValidatorIndex}
    -- The update admits `entrant`: it is in the new core and was not a retained member.
    (entered : entrant ∈ core) (new : entrant ∉ retained)
    -- The update could seat `waiter`, and did not.
    (eligible : CoreEligible state candidates retained waiter) (waits : waiter ∉ core) :
    -- The admitted validator ranks before the other one.
    RankLt (readRank state epoch) entrant waiter ∧
      -- So it weighs at least as much.
      effectiveBalanceNat state waiter ≤ effectiveBalanceNat state entrant := by
  obtain ⟨-, ⟨-, -, -, frozen⟩ | ⟨-, churn, left, sorted, staying, staying', displaced, admitted,
    waiting, -, -, order, reads, members, stayingPerm, -, stayingEq, -, split, corePerm, -, -,
    leaves, -⟩⟩ :=
    update_view candidatesOk computed retainedOk
  · exact absurd ((frozen entrant).mp entered) new
  have inAdmitted : entrant ∈ admitted := by
    rcases List.mem_append.mp (corePerm.mem_iff.mp entered) with early | late
    · exact absurd (stayingPerm.mem_iff.mp (stayingEq ▸ List.mem_append_left _ early)) new
    · exact late
  have inTarget : entrant ∈ sorted.take config.CORE_SIZE.toNat :=
    (List.mem_filter.mp (split ▸ List.mem_append_left _ inAdmitted)).1
  have waiterSorted := (members waiter).mpr eligible
  have before : RankLt (readRank state epoch) entrant waiter := by
    by_cases wanted : waiter ∈ sorted.take config.CORE_SIZE.toNat
    · -- Both are entrants, since no member of the target leaves the core.
      --
      -- The walk admits the first of them.
      have outside : waiter ∉ retained := fun held => leaves waiter held waits wanted
      have listed : waiter ∈ admitted ++ waiting :=
        split ▸ List.mem_filter.mpr ⟨wanted, by simpa using outside⟩
      have behind : waiter ∈ waiting := (List.mem_append.mp listed).resolve_left fun early =>
        waits (corePerm.mem_iff.mpr (List.mem_append_right _ early))
      have listOrder : (admitted ++ waiting).Pairwise (RankLt (readRank state epoch)) :=
        split ▸ (order.sublist (List.take_sublist _ _)).filter _
      exact (List.pairwise_append.mp listOrder).2.2 entrant inAdmitted waiter behind
    · exact pairwise_of_mem_take order inTarget waiterSorted wanted
  exact ⟨before, effectiveBalanceNat_le_of_rankLt (reads entrant (List.mem_of_mem_take inTarget))
    (reads waiter waiterSorted) before⟩

/-- **Heavy members keep their seats, whatever the seed.**

Take a retained member and the other eligible validators that weigh at least as much.

When they are fewer than `CORE_SIZE`, the member stays in the core.

The seed orders validators of equal balance, so ties count against the member here. -/
theorem coreUpdate_mem_of_few_heavier
    -- The candidates of the epoch.
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    -- The update gives the epoch the core `core`.
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    -- `retained` holds the members of the previous core that are active in the epoch.
    (retainedOk : coreRetained state pq epoch = .ok retained)
    -- `member` is a retained member.
    {member : ValidatorIndex} (held : member ∈ retained)
    -- `others` holds every other eligible validator that weighs at least as much as the member.
    {others : Finset ValidatorIndex}
    -- A tie counts, since the seed decides it.
    (heavier : ∀ other, other ≠ member → CoreEligible state candidates retained other →
      effectiveBalanceNat state member ≤ effectiveBalanceNat state other → other ∈ others)
    -- There are fewer of them than seats.
    (few : others.card < config.CORE_SIZE.toNat) : member ∈ core := by
  obtain ⟨-, ⟨-, -, -, frozen⟩ | ⟨-, -, -, sorted, -, -, -, -, -, -, distinct, order, reads,
    members, -, -, -, -, -, -, -, -, leaves, -⟩⟩ := update_view candidatesOk computed retainedOk
  · exact (frozen member).mpr held
  by_contra gone
  have inSorted := (members member).mpr (.inl held)
  -- Outside the core, the member is outside the target.
  have outside : member ∉ sorted.take config.CORE_SIZE.toNat := fun first =>
    leaves member held gone first
  have long : (sorted.take config.CORE_SIZE.toNat).length = config.CORE_SIZE.toNat := by
    rw [List.length_take]
    refine Nat.min_eq_left (Nat.le_of_not_lt fun short => outside ?_)
    rwa [List.take_of_length_le (Nat.le_of_lt short)]
  -- Then `CORE_SIZE` other eligible validators rank before it, and weigh at least as much.
  have inside : (sorted.take config.CORE_SIZE.toNat).toFinset ⊆ others := by
    intro other listed
    have first := List.mem_toFinset.mp listed
    have before := pairwise_of_mem_take order first inSorted outside
    exact heavier other (fun same => outside (same ▸ first))
      ((members other).mp (List.mem_of_mem_take first))
      (effectiveBalanceNat_le_of_rankLt (reads other (List.mem_of_mem_take first))
        (reads member inSorted) before)
  have := Finset.card_le_card inside
  rw [List.toFinset_card_of_nodup (distinct.sublist (List.take_sublist _ _)), long] at this
  omega

/-- **The core loses seats only to exits, and nobody is displaced while a seat is free.**

The retained core is the previous core's members that are still active.

The new core has at least as many members, so a full retained core gives a full core.

When a retained member leaves, the new core is full. -/
theorem coreUpdate_seats
    -- The candidates of the epoch.
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    -- The update gives the epoch the core `core`.
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    -- `retained` holds the members of the previous core that are active in the epoch.
    (retainedOk : coreRetained state pq epoch = .ok retained) :
    -- The core has at least as many members as it retained.
    retained.length ≤ core.length ∧
      -- When a retained member lost its seat, the core is full.
      ((∃ member ∈ retained, member ∉ core) → config.CORE_SIZE.toNat ≤ core.length) := by
  obtain ⟨distinct, ⟨-, -, -, frozen⟩ | ⟨-, -, -, sorted, staying, staying', displaced, admitted,
    -, -, -, -, -, -, stayingPerm, -, stayingEq, pops, -, corePerm, full, -⟩⟩ :=
    update_view candidatesOk computed retainedOk
  · exact ⟨(distinct.subperm fun v held => (frozen v).mpr held).length_le,
      fun ⟨member, held, gone⟩ => absurd ((frozen member).mpr held) gone⟩
  · refine ⟨?_, fun ⟨member, held, gone⟩ => full.resolve_left fun none => gone ?_⟩
    · rw [← stayingPerm.length_eq, stayingEq, corePerm.length_eq, List.length_append,
        List.length_append]
      omega
    · subst none
      rw [List.append_nil] at stayingEq
      exact corePerm.mem_iff.mpr (List.mem_append_left _
        (stayingEq ▸ stayingPerm.mem_iff.mpr held))

/-- **A validator waits only when the budget cannot pay for the first one in line.**

Take an eligible validator that is left out, though a seat is free or it ranks before a member.

Then the budget that the update carries on is below the cost of the first one in line. -/
theorem coreUpdate_waiting_unfunded
    -- The candidates of the epoch.
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    -- The update gives the epoch the core `core`.
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    -- `retained` holds the members of the previous core that are active in the epoch.
    (retainedOk : coreRetained state pq epoch = .ok retained)
    -- The update ranks the validators: there is no leak, or no member to retain.
    (ranked : inInactivityLeak state = .ok false ∨ retained = [])
    -- The retained core fits its seats, as on a run from before PQ.
    --
    -- `Run.attestingSetsSized_of_lt` proves that.
    (sized : retained.length ≤ config.CORE_SIZE.toNat)
    -- The update could seat `waiter`.
    {waiter : ValidatorIndex} (eligible : CoreEligible state candidates retained waiter)
    -- It did not.
    (waits : waiter ∉ core)
    -- A seat is free, or `waiter` ranks before a member of the new core.
    (claim : core.length < config.CORE_SIZE.toNat ∨ ∃ member ∈ core,
      RankLt (readRank state epoch) waiter member) :
    -- The budget is the carried balance and the churn limit.
    --
    -- It pays for each new member once and for each displaced one twice.
    --
    -- The rest is carried on.
    (∃ churn, getCoreEntryChurnLimit config state = .ok churn ∧
      (state.coreEntryBalance pq).toNat + churn.toNat = (after.coreEntryBalance pq).toNat +
        stake (effectiveBalanceNat state) (core.toFinset \ retained.toFinset) +
        2 * stake (effectiveBalanceNat state) (retained.toFinset \ core.toFinset)) ∧
    -- `first` is eligible and left out, and was not a member.
    ∃ first, first ∉ core ∧ first ∉ retained ∧ CoreEligible state candidates retained first ∧
      -- It ranks before every other eligible validator that is left out.
      (∀ other, CoreEligible state candidates retained other → other ∉ core →
        other = first ∨ RankLt (readRank state epoch) first other) ∧
      -- With a free seat, its cost is its effective balance.
      (core.length < config.CORE_SIZE.toNat →
        (after.coreEntryBalance pq).toNat < effectiveBalanceNat state first) ∧
      -- In a full core, its cost adds twice the balance of the last member in rank order.
      (config.CORE_SIZE.toNat ≤ core.length → ∃ last ∈ core,
        (∀ member ∈ core, member = last ∨ RankLt (readRank state epoch) member last) ∧
        (after.coreEntryBalance pq).toNat <
          effectiveBalanceNat state first + 2 * effectiveBalanceNat state last) := by
  obtain ⟨distinct, ⟨leak, some, -, -⟩ | ⟨-, churn, left, sorted, staying, staying', displaced,
    admitted, waiting, churnOk, sortedNodup, order, reads, members, stayingPerm, stayingOrder,
    stayingEq, -, split, corePerm, freed, most, leaves, spent, carried, stop⟩⟩ :=
    update_view candidatesOk computed retainedOk
  · rcases ranked with calm | empty
    · rw [calm] at leak
      cases leak
    · exact absurd empty some
  have waiterSorted := (members waiter).mpr eligible
  -- The walk leaves someone waiting: otherwise the core would hold the whole target.
  have notEmpty : waiting ≠ [] := by
    intro none
    rw [none, List.append_nil] at split
    have targetIn : ∀ v ∈ sorted.take config.CORE_SIZE.toNat, v ∈ core := by
      intro v wanted
      by_cases held : v ∈ retained
      · by_contra gone
        exact leaves v held gone wanted
      · exact corePerm.mem_iff.mpr (List.mem_append_right _
          (split ▸ List.mem_filter.mpr ⟨wanted, by simpa using held⟩))
    have outside : waiter ∉ sorted.take config.CORE_SIZE.toNat := fun wanted =>
      waits (targetIn waiter wanted)
    have long : (sorted.take config.CORE_SIZE.toNat).length = config.CORE_SIZE.toNat := by
      rw [List.length_take]
      refine Nat.min_eq_left (Nat.le_of_not_lt fun short => outside ?_)
      rwa [List.take_of_length_le (Nat.le_of_lt short)]
    have targetNodup := sortedNodup.sublist (List.take_sublist config.CORE_SIZE.toNat sorted)
    rcases claim with free | ⟨member, inCore, behind⟩
    · have := (targetNodup.subperm fun v wanted => targetIn v wanted).length_le
      omega
    · -- The member ranks after the waiter, so it is outside the target and one seat too many.
      have far : member ∉ sorted.take config.CORE_SIZE.toNat := fun wanted =>
        outside (mem_take_of_rankLt order wanted waiterSorted behind)
      have := ((List.nodup_cons.mpr ⟨far, targetNodup⟩).subperm (l₂ := core) fun v listed => by
        rcases List.mem_cons.mp listed with rfl | wanted
        · exact inCore
        · exact targetIn v wanted).length_le
      rw [List.length_cons] at this
      omega
  obtain ⟨first, later, waitingEq⟩ := List.exists_cons_of_ne_nil notEmpty
  obtain ⟨balance, cost, balanceOk, costOk, short⟩ := stop first later waitingEq
  have listed : first ∈ (sorted.take config.CORE_SIZE.toNat).filter (!retained.contains ·) := by
    rw [split, waitingEq]
    simp
  obtain ⟨wanted, new⟩ := List.mem_filter.mp listed
  have firstNew : first ∉ retained := by simpa using new
  have listOrder : (admitted ++ waiting).Pairwise (RankLt (readRank state epoch)) :=
    split ▸ (order.sublist (List.take_sublist _ _)).filter _
  have firstOut : first ∉ core := by
    intro inCore
    rcases List.mem_append.mp (corePerm.mem_iff.mp inCore) with early | late
    · exact firstNew (stayingPerm.mem_iff.mp (stayingEq ▸ List.mem_append_left _ early))
    · exact rankLt_irrefl first ((List.pairwise_append.mp listOrder).2.2 first late first
        (by simp [waitingEq]))
  have ahead : ∀ other, CoreEligible state candidates retained other → other ∉ core →
      other = first ∨ RankLt (readRank state epoch) first other := by
    intro other otherEligible otherWaits
    by_cases target : other ∈ sorted.take config.CORE_SIZE.toNat
    · -- One in the target is an entrant, since no member of the target leaves the core.
      have outside : other ∉ retained := fun held => leaves other held otherWaits target
      have inLine : other ∈ admitted ++ waiting :=
        split ▸ List.mem_filter.mpr ⟨target, by simpa using outside⟩
      have behind := (List.mem_append.mp inLine).resolve_left fun early =>
        otherWaits (corePerm.mem_iff.mpr (List.mem_append_right _ early))
      rw [waitingEq] at behind listOrder
      rcases List.mem_cons.mp behind with same | after'
      · exact .inl same
      · exact .inr ((List.pairwise_cons.mp (List.pairwise_append.mp listOrder).2.1).1 _ after')
    · exact .inr (pairwise_of_mem_take order wanted ((members other).mpr otherEligible) target)
  have shortNat := UInt64.lt_iff_toNat_lt.mp short
  have balanceNat := effectiveBalanceNat_of_ok balanceOk
  obtain ⟨free, displacing⟩ := coreEntrantCost_ok costOk
  have carriedNat := congrArg UInt64.toNat (carried notEmpty)
  have admittedNew : ∀ v ∈ admitted, v ∉ retained := fun v late held => by
    have := (List.mem_filter.mp (split ▸ List.mem_append_left _ late)).2
    simp [held] at this
  have targetNodup := sortedNodup.sublist (List.take_sublist config.CORE_SIZE.toNat sorted)
  have listNodup : (admitted ++ waiting).Nodup := split ▸ targetNodup.filter _
  have stayingNodup : (staying' ++ displaced).Nodup :=
    stayingEq ▸ stayingPerm.nodup_iff.mpr distinct
  have stays : ∀ v ∈ staying', v ∈ core ∧ v ∈ retained := fun v early =>
    ⟨corePerm.mem_iff.mpr (List.mem_append_left _ early),
      stayingPerm.mem_iff.mp (stayingEq ▸ List.mem_append_left _ early)⟩
  refine ⟨⟨churn, churnOk, ?_⟩, first, firstOut, firstNew,
    (members first).mp (List.mem_of_mem_take wanted), ahead, fun seat => ?_, fun full => ?_⟩
  · -- The admitted are the new members, and the displaced are the retained ones that leave.
    have entered : core.toFinset \ retained.toFinset = admitted.toFinset := by
      ext v
      simp only [Finset.mem_sdiff, List.mem_toFinset, corePerm.mem_iff, List.mem_append]
      exact ⟨fun ⟨inCore, new⟩ => inCore.resolve_left fun early => new (stays v early).2,
        fun late => ⟨.inr late, admittedNew v late⟩⟩
    have left' : retained.toFinset \ core.toFinset = displaced.toFinset := by
      ext v
      simp only [Finset.mem_sdiff, List.mem_toFinset, corePerm.mem_iff, List.mem_append,
        ← stayingPerm.mem_iff, stayingEq]
      refine ⟨fun ⟨held, gone⟩ => held.resolve_left fun early => gone (.inl early),
        fun out => ⟨.inr out, ?_⟩⟩
      rintro (early | late)
      · exact (List.nodup_append.mp stayingNodup).2.2 v early v out rfl
      · exact admittedNew v late (stayingPerm.mem_iff.mp (stayingEq ▸ List.mem_append_right _ out))
    unfold stake
    rw [entered, left', List.sum_toFinset _ (List.nodup_append.mp listNodup).1,
      List.sum_toFinset _ (List.nodup_append.mp stayingNodup).2.1, carriedNat]
    exact spent
  · rw [free (by simpa using seat)] at shortNat
    omega
  · obtain ⟨front, last, lastEq, displacedBalance, displacedOk, costNat⟩ :=
      displacing (by simpa using full)
    have lastNat := effectiveBalanceNat_of_ok displacedOk
    have lastIn : last ∈ staying' := by simp [lastEq]
    rw [stayingEq, lastEq] at stayingOrder
    have lastSorted : last ∈ sorted := (members last).mpr (.inl (stays last lastIn).2)
    -- In a full core with a waiting entrant, the last retained member is outside the target.
    have lastOut : last ∉ sorted.take config.CORE_SIZE.toNat := by
      intro inTarget
      have sub : first :: (staying' ++ admitted) ⊆ sorted.take config.CORE_SIZE.toNat := by
        intro v listed
        rcases List.mem_cons.mp listed with rfl | listed
        · exact wanted
        rcases List.mem_append.mp listed with early | late
        · have inList := early
          rw [lastEq] at early
          rcases List.mem_append.mp early with inFront | same
          · exact mem_take_of_rankLt order inTarget ((members v).mpr (.inl (stays v inList).2))
              ((List.pairwise_append.mp (List.pairwise_append.mp stayingOrder).1).2.2 v inFront
                last (by simp))
          · exact List.mem_singleton.mp same ▸ inTarget
        · exact (List.mem_filter.mp (split ▸ List.mem_append_left _ late)).1
      have once : (first :: (staying' ++ admitted)).Nodup := by
        refine List.nodup_cons.mpr ⟨fun listed => firstOut (corePerm.mem_iff.mpr listed),
          List.nodup_append.mpr ⟨(List.nodup_append.mp stayingNodup).1,
            (List.nodup_append.mp listNodup).1, ?_⟩⟩
        rintro v early _ late rfl
        exact admittedNew v late (stays v early).2
      have short := (once.subperm sub).length_le
      rw [List.length_cons, ← corePerm.length_eq] at short
      have := List.length_take_le config.CORE_SIZE.toNat sorted
      omega
    refine ⟨last, (stays last lastIn).1, fun member inCore => ?_, by omega⟩
    rcases List.mem_append.mp (corePerm.mem_iff.mp inCore) with early | late
    swap
    · exact .inr (pairwise_of_mem_take order
        (List.mem_filter.mp (split ▸ List.mem_append_left _ late)).1 lastSorted lastOut)
    rw [lastEq] at early
    rcases List.mem_append.mp early with inFront | same
    · exact .inr ((List.pairwise_append.mp (List.pairwise_append.mp stayingOrder).1).2.2 member
        inFront last (by simp))
    · exact .inl (List.mem_singleton.mp same)

end EthLib.Consensus
