import PqRing.Keys
import PqRing.Upgrade
import PqRing.OrbitNodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Dedup

/-!
# A conditional quorum lemma on the ring, over the core

Row "Byzantine orbit stake is a hypothesis; accountable safety" of `statements.md`.

It is accepted as a conditional quorum lemma.

At PQ it counts the core only (PQ-FORK.md, "Ring: accountable safety counts the core only").

Spec 613c2731b justifies with the core's target votes, weighed against the core's stake.

It is not accountable safety for FFG finality: the bridge to real finality is open (below).

The statements are deterministic.

Byzantine stake is a premise over every index, the orbit included.

No orbit member is assumed honest.

## The statements

- **A1, `quorum_overlap`.** Two supermajorities overlap in the weight their sets share.

  Each set loses a third of its weight in the bound.
- **A2′, `core_turnover`.** One `updateCore` adds at most its entry budget to the core.

  The budget is the entry balance, the core entry churn and the weight that left the core.

  The core entry churn is half the consolidation churn; the weight that left is `leftWeight`.

  The members that left exited or were slashed.

  Their seats refill outside the churn limits, funded by their weight (613c2731b).

  The old members that are still candidates and are displaced weigh at most what entered.
- **A3, `accountable_safety`.** It takes two vote certificates, each a supermajority of its core.

  Each core is the core of a ring epoch, read through `getAttestingSet`.

  The certificates count the core only.

  Let every common signer's two votes be a slashable pair.

  The theorem also assumes `inX`: each common signer is an index of the registry at `X`.

  Each such signer then has one key on both branches.

  A sum bounds the first core's weight.

  It is three times their weight, plus twice the first-only stake and once the second-only stake.

  So a third of the core stake is slashable, less the core turnover.

  The theorem does not derive FFG finality.

  `accountable_safety_next` reads that turnover across one `updateCore` through A2′.

  It is five times the weight that left the core and three entry budgets.
- **A4, `no_conflict_of_byzantine`.** It is the contrapositive with a Byzantine set.

  Below the bound, every common signer cannot have voted a slashable pair.

## What the certificate is, and what is a premise

- **A conditional vote certificate.** `Finalization` is a supermajority of a ring epoch's core.

  Its signers are core members, and the supermajority is over the core's weight.

  That weight is floored at one `EFFECTIVE_BALANCE_INCREMENT`, as `get_total_core_balance` reads it.

  The ring model has no justification step, so the floor is stated here.

  Each signer has one vote, whose target is the certificate's checkpoint.

  The ring epoch need not equal the target epoch.

  The votes are not authenticated, and no FFG finalization is derived.
- **Slashable pairs, not conflicting checkpoints.** `conflict` assumes the votes' slashability.

  Every overlapping pair of votes is slashable by that premise.

  It does not require the checkpoints to conflict.

  No signed target is a finalized checkpoint here.

  `double_vote` proves that premise for two different checkpoints of one epoch.
- **The span.** The intended application is one epoch or two consecutive epochs.
  Commit 9c6061a83 (on branch work/pari/pq-ring-accountable) records that ruling.
  It wrote the wording after a cross-family recheck.
  Commit 6211075a5 copied the file byte-for-byte from ae1021002 onto pq-ring.
  That copy preserves the span wording.

  A3's two epochs are not restricted.
- **Keys.** Both branches' PQ segments run from one common PQ state `X` (`KChain`).

  Both start from one legacy set `L₀` at `X`.

  `X` is a common PQ state, not a finalized checkpoint.

  The caller supplies that each common signer existed at `X` (`inX`).

  Every step keeps the key of each validator of its registry, so such a signer keeps its key of `X`.

  The certificate no longer derives `inX` from a finalized checkpoint.

  The ring model has no finality step, and its candidates carry no eligibility stamp.

  It is active at `e₁ ≥ F`, so K0 makes it legacy on neither branch.

  That is `KChain.legacy_not_active`, from `LegacyExited L₀ F` at `X`.
- **Across the upgrade.** The first PQ core is the upgrade's core filtered by the candidates.

  That is pq-orbit 0067c1d0b; the upgrade has no entry budget, so A2′ does not read it.

## The bridge to FFG finality is open

The spec tests the previous and the current core's target votes against the current core total.

That is `process_justification_and_finalization` at 613c2731b.

Phase0 beacon-chain.md :1974–2002 finalizes older checkpoints through the justification bits.

So the certificate's supermajority of its own core is not the spec's test.

A GPT reviewer's separation over cores: previous target 60 of total 120, current total 90.

It passes the spec and fails the certificate.

Deriving certificates from FFG finality is a separate open row.

## The Heze tail

Take a Heze-era validator whose key was registered after the last pre-fork finalized checkpoint.

It cannot register again under PQ: from 1747ff569 the PQ state holds no registration list.

And no PQ step writes the key fields of an existing validator.

Its stake is excluded from accountable safety for a class of conflicts.

In this model their last shared finalized checkpoint precedes the historical PQ upgrade epoch.

The direct upgrade uses `IZAR_FORK_EPOCH` instead.

Nothing else ends that exclusion.

From pq-orbit 895561cf3 the upgrade drops each registration written after the finalized slot.

So such a validator takes its derived key on that branch, which no one can sign with.

Two usable keys remain when one branch's pre-upgrade finalized checkpoint is not on the other.

Two finalized checkpoints that both lie in the shared prefix give no second usable key.

The Heze-tail exclusion concerns conflicts whose last shared finalized checkpoint predates the fork.

A common PQ state alone does not date that checkpoint.

So the statements here do not cover those conflicts.
-/

namespace EthLib.Consensus.Ring.AccountableSafety

open Base Uint64 BigOperators

variable {preset : Preset} {config : Config}

/-- A1: two supermajorities overlap in the weight their counted sets share, less a third of each.

In whole numbers: `3·w(Q₁ ∩ Q₂) + w A₁ + w A₂ ≥ 3·w(A₁ ∩ A₂)`. -/
theorem quorum_overlap {α : Type} [DecidableEq α] (w : α → ℕ) {A₁ A₂ Q₁ Q₂ : Finset α}
    (sub₁ : Q₁ ⊆ A₁) (sub₂ : Q₂ ⊆ A₂)
    (super₁ : 2 * (∑ i ∈ A₁, w i) ≤ 3 * (∑ i ∈ Q₁, w i))
    (super₂ : 2 * (∑ i ∈ A₂, w i) ≤ 3 * (∑ i ∈ Q₂, w i)) :
    3 * (∑ i ∈ A₁ ∩ A₂, w i) ≤
      3 * (∑ i ∈ Q₁ ∩ Q₂, w i) + (∑ i ∈ A₁, w i) + (∑ i ∈ A₂, w i) := by
  -- Inclusion and exclusion, for the quorums and for the counted sets.
  have quorums := Finset.sum_union_inter (s₁ := Q₁) (s₂ := Q₂) (f := w)
  have sets := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := w)
  -- The union of the quorums lies in the union of the counted sets.
  have union : (∑ i ∈ Q₁ ∪ Q₂, w i) ≤ (∑ i ∈ A₁ ∪ A₂, w i) :=
    Finset.sum_le_sum_of_subset (Finset.union_subset_union sub₁ sub₂)
  omega

/-! ## A2′: one update adds at most its entry budget, and displaces at most what it adds -/

/-- The weight of a validator at a ring state: its effective balance, 0 outside the registry. -/
def weight (s : RingState preset) (i : ValidatorIndex) : ℕ := (effectiveBalanceOf s i).toNat

private theorem bind_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {b : β} :
    x >>= g = .ok b ↔ ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem foldl_lowest_mem (s : RingState preset) :
    ∀ (rest : List ValidatorIndex) (best : ValidatorIndex),
      rest.foldl (fun best i => if ranksBelow s i best then i else best) best ∈ best :: rest
  | [], best => by simp
  | j :: rest, best => by
    simp only [List.foldl_cons]
    split
    · have := foldl_lowest_mem s rest j
      simp only [List.mem_cons] at this ⊢
      tauto
    · have := foldl_lowest_mem s rest best
      simp only [List.mem_cons] at this ⊢
      tauto

private theorem lowest_mem {s : RingState preset} {core : List ValidatorIndex} {l : ValidatorIndex}
    (ok : getLowestBalanceCoreValidator s core = .ok l) : l ∈ core := by
  cases core with
  | nil => simp [getLowestBalanceCoreValidator, throw, throwThe, MonadExceptOf.throw] at ok
  | cons first rest =>
    simp only [getLowestBalanceCoreValidator, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact foldl_lowest_mem s rest first

private theorem toFinset_erase {l : List ValidatorIndex} (nodup : l.Nodup) (x : ValidatorIndex) :
    (l.erase x).toFinset = l.toFinset.erase x := by
  ext y
  simp only [List.mem_toFinset, Finset.mem_erase, nodup.mem_erase_iff]

private theorem toFinset_insert (l : List ValidatorIndex) (x : ValidatorIndex) :
    (l.insert x).toFinset = insert x l.toFinset := by
  ext y
  simp

/-- The loop of `updateCore` pays for each entrant.

Each displaced member weighs less than the entrant that displaces it. -/
private theorem admitEntrants_bound {rc : RingConfig} {s : RingState preset}
    (c₀ : Finset ValidatorIndex) (B : ℕ) :
    ∀ (rest core : List ValidatorIndex) (budget : Gwei) {out : List ValidatorIndex}
      {waiting : Option Gwei},
      admitEntrants rc s core rest budget = .ok (out, waiting) →
      core.Nodup → rest.Nodup → (∀ j ∈ rest, j ∉ core ∧ j ∉ c₀) →
      (∑ i ∈ core.toFinset \ c₀, weight s i) + budget.toNat ≤ B →
      (∑ i ∈ c₀ \ core.toFinset, weight s i) ≤ (∑ i ∈ core.toFinset \ c₀, weight s i) →
      (∑ i ∈ out.toFinset \ c₀, weight s i) ≤ B ∧
        (∑ i ∈ c₀ \ out.toFinset, weight s i) ≤ (∑ i ∈ out.toFinset \ c₀, weight s i)
  | [], core, budget, out, waiting, ok, _, _, _, paid, displaced => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact ⟨by omega, displaced⟩
  | index :: rest, core, budget, out, waiting, ok, nodup, restNodup, apart, paid, displaced => by
    obtain ⟨notCore, notStart⟩ := apart index (by simp)
    have restApart : ∀ j ∈ rest, j ∉ core ∧ j ∉ c₀ := fun j m => apart j (by simp [m])
    have restNodup' := (List.nodup_cons.mp restNodup)
    unfold admitEntrants at ok
    obtain ⟨enter, enterOk, ok⟩ := bind_ok.mp ok
    cases enter
    · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at ok
      obtain ⟨rfl, -⟩ := ok
      exact ⟨by omega, displaced⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    by_cases short : budget < effectiveBalanceOf s index
    · simp only [short, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, -⟩ := ok
      exact ⟨by omega, displaced⟩
    simp only [short, ↓reduceIte] at ok
    obtain ⟨core', coreOk, ok⟩ := bind_ok.mp ok
    have fits : (effectiveBalanceOf s index).toNat ≤ budget.toNat := by
      rw [UInt64.lt_iff_toNat_lt] at short; omega
    have left : (budget - effectiveBalanceOf s index).toNat =
        budget.toNat - (effectiveBalanceOf s index).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits)
    have notIn : index ∉ core.toFinset := by simpa using notCore
    unfold enterCore at coreOk
    by_cases free : core.length < rc.CORE_SIZE.toNat
    · simp only [free, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at coreOk
      subst coreOk
      have set : (core.insert index).toFinset \ c₀ = insert index (core.toFinset \ c₀) := by
        rw [toFinset_insert, Finset.insert_sdiff_of_notMem _ notStart]
      have kept : c₀ \ (core.insert index).toFinset = c₀ \ core.toFinset := by
        rw [toFinset_insert]
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨a, -, b⟩
          exact ⟨a, b⟩
        · rintro ⟨a, b⟩
          exact ⟨a, fun same => notStart (same ▸ a), b⟩
      have sumSet := Finset.sum_insert (f := weight s) (fun m => notIn (Finset.mem_sdiff.mp m).1)
        (s := core.toFinset \ c₀)
      refine admitEntrants_bound c₀ B rest _ _ ok (nodup.insert) restNodup'.2
        (fun j m => ⟨fun mem => ?_, (restApart j m).2⟩) ?_ ?_
      · rcases List.mem_insert_iff.mp mem with same | inCore
        · exact restNodup'.1 (same ▸ m)
        · exact (restApart j m).1 inCore
      · rw [set, sumSet, left]; unfold weight at *; omega
      · rw [set, sumSet, kept]; unfold weight at *; omega
    · simp only [free, ↓reduceIte] at coreOk
      obtain ⟨l, lowOk, coreOk⟩ := bind_ok.mp coreOk
      simp only [pure, Except.pure, Except.ok.injEq] at coreOk
      subst coreOk
      -- `canEnterCore` read the same lowest validator and found it lighter.
      have lighter : (effectiveBalanceOf s l).toNat < (effectiveBalanceOf s index).toNat := by
        unfold canEnterCore at enterOk
        simp only [free, ↓reduceIte] at enterOk
        rw [lowOk] at enterOk
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, decide_eq_true_eq]
          at enterOk
        exact UInt64.lt_iff_toNat_lt.mp enterOk
      have lMem : l ∈ core.toFinset := List.mem_toFinset.mpr (lowest_mem lowOk)
      have eraseNodup := nodup.erase l
      have shape :
          ((core.erase l).insert index).toFinset = insert index (core.toFinset.erase l) := by
        rw [toFinset_insert, toFinset_erase nodup]
      have notErased : index ∉ core.toFinset.erase l := fun m => notIn (Finset.mem_of_mem_erase m)
      refine admitEntrants_bound c₀ B rest _ _ ok eraseNodup.insert restNodup'.2
        (fun j m => ⟨fun mem => ?_, (restApart j m).2⟩) ?_ ?_
      · rcases List.mem_insert_iff.mp mem with same | inCore
        · exact restNodup'.1 (same ▸ m)
        · exact (restApart j m).1 (List.mem_of_mem_erase inCore)
      all_goals
        rw [shape]
        have newSet : insert index (core.toFinset.erase l) \ c₀ =
            insert index ((core.toFinset \ c₀).erase l) := by
          rw [Finset.insert_sdiff_of_notMem _ notStart, Finset.erase_sdiff_comm]
        rw [newSet, Finset.sum_insert (fun m => notErased
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp m).1,
            (Finset.mem_sdiff.mp (Finset.mem_erase.mp m).2).1⟩))]
        by_cases startL : l ∈ c₀
        · have same : (core.toFinset \ c₀).erase l = core.toFinset \ c₀ :=
            Finset.erase_eq_of_notMem (fun m => (Finset.mem_sdiff.mp m).2 startL)
          have lost :
              c₀ \ insert index (core.toFinset.erase l) = insert l (c₀ \ core.toFinset) := by
            ext y
            by_cases yl : y = l
            · subst yl
              have ne : y ≠ index := fun same => notStart (same ▸ startL)
              simp [startL, lMem, ne]
            · by_cases yi : y = index
              · subst yi
                simp [notStart, yl]
              · simp [yl, yi]
          have lNot : l ∉ c₀ \ core.toFinset := fun m => (Finset.mem_sdiff.mp m).2 lMem
          rw [same]
          try rw [lost, Finset.sum_insert lNot]
          unfold weight at *
          omega
        · have lIn : l ∈ core.toFinset \ c₀ := Finset.mem_sdiff.mpr ⟨lMem, startL⟩
          have back := Finset.sum_erase_add _ (weight s) lIn
          have lost : c₀ \ insert index (core.toFinset.erase l) = c₀ \ core.toFinset := by
            ext y
            by_cases yl : y = l
            · subst yl
              simp [startL]
            · by_cases yi : y = index
              · subst yi
                simp [notStart]
              · simp [yl, yi]
          try rw [lost]
          unfold weight at *
          omega

/-- Each member of the core that `admitEntrants` returns was in the core or among the entrants. -/
private theorem admitEntrants_mem {rc : RingConfig} {s : RingState preset} :
    ∀ (rest core : List ValidatorIndex) (budget : Gwei) {out : List ValidatorIndex}
      {waiting : Option Gwei}, admitEntrants rc s core rest budget = .ok (out, waiting) →
      ∀ i ∈ out, i ∈ core ∨ i ∈ rest
  | [], core, budget, out, waiting, ok, i, member => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact .inl member
  | index :: rest, core, budget, out, waiting, ok, i, member => by
    unfold admitEntrants at ok
    obtain ⟨enter, -, ok⟩ := bind_ok.mp ok
    cases enter
    · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at ok
      obtain ⟨rfl, -⟩ := ok
      exact .inl member
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    by_cases short : budget < effectiveBalanceOf s index
    · simp only [short, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, -⟩ := ok
      exact .inl member
    simp only [short, ↓reduceIte] at ok
    obtain ⟨core', coreOk, ok⟩ := bind_ok.mp ok
    -- The entered core holds the old core, less one member, and the entrant.
    have entered : ∀ j ∈ core', j ∈ core ∨ j = index := by
      intro j m
      unfold enterCore at coreOk
      split at coreOk
      · simp only [pure, Except.pure, Except.ok.injEq] at coreOk
        subst coreOk
        rcases List.mem_insert_iff.mp m with rfl | m
        · exact .inr rfl
        · exact .inl m
      · obtain ⟨l, -, coreOk⟩ := bind_ok.mp coreOk
        simp only [pure, Except.pure, Except.ok.injEq] at coreOk
        subst coreOk
        rcases List.mem_insert_iff.mp m with rfl | m
        · exact .inr rfl
        · exact .inl (List.mem_of_mem_erase m)
    rcases admitEntrants_mem rest core' _ ok i member with inCore | inRest
    · rcases entered i inCore with old | rfl
      · exact .inl old
      · exact .inr (by simp)
    · exact .inr (by simp [inRest])

/-- A checked sum from `acc` over a list is `acc` plus the sum on `Nat`. -/
private theorem foldlM_addChecked {f : ValidatorIndex → Gwei} :
    ∀ (l : List ValidatorIndex) (acc r : Gwei),
      l.foldlM (fun sum index => addChecked sum (f index)) acc = .ok r →
      r.toNat = acc.toNat + (l.map fun i => (f i).toNat).sum
  | [], acc, r, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    simp [ok]
  | i :: l, acc, r, ok => by
    simp only [List.foldlM_cons] at ok
    obtain ⟨mid, midOk, ok⟩ := bind_ok.mp ok
    have step := (addChecked_ok_iff.mp midOk).2
    rw [foldlM_addChecked l mid r ok, step]
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem arith_ok {α : Type} {x : Except ArithError α} {a : α} :
    arith x = .ok a ↔ x = .ok a := by
  cases x <;> simp [arith, Except.mapError]

/-- The entry churn that `updateCore` reads: `getCoreEntryChurnLimit`, half the consolidation churn.

It is 0 when the read fails, which a successful update outside a leak excludes. -/
def entryChurn (config : Config) (s : RingState preset) : ℕ :=
  match getCoreEntryChurnLimit config s with
  | .ok rate => rate.toNat
  | .error _ => 0

/-- The weight of the members of `core` that are no longer candidates.

They exited or were slashed, and `updateCore` funds their seats with this weight (613c2731b). -/
def leftWeight (s : RingState preset) (core candidates : List ValidatorIndex) : ℕ :=
  ∑ i ∈ core.toFinset \ (core.filter (candidates.contains ·)).toFinset, weight s i

/-- A2′: one successful `updateCore` adds at most its entry budget to the core.

The budget is the entry balance, the core entry churn and the weight that left (`leftWeight`).

The seats of the members that left refill outside the churn limits (613c2731b).

Each displaced old member that is still a candidate weighs less than its entrant.

So the displaced weight is at most the added weight.

During an inactivity leak no validator enters, and both are 0. -/
theorem core_turnover {rc : RingConfig} {s out : RingState preset} {epoch prev : Epoch}
    {set : AttestingSet} {candidates final : List ValidatorIndex} (nodup : candidates.Nodup)
    (pred : arith (subChecked epoch 1) = .ok prev) (read : getAttestingSet s prev = .ok set)
    (ok : updateCore config rc s epoch candidates = .ok (out, final)) :
    (∑ i ∈ final.toFinset \ set.core.toFinset, weight s i) ≤
        s.coreEntryBalance.toNat + entryChurn config s + leftWeight s set.core candidates ∧
      (∑ i ∈ (set.core.filter (candidates.contains ·)).toFinset \ final.toFinset, weight s i) ≤
        (∑ i ∈ final.toFinset \ set.core.toFinset, weight s i) := by
  -- The kept members, as a list and as a set.
  set kept := (set.core.filter (candidates.contains ·)).dedup with keptDef
  have keptNodup : kept.Nodup := List.nodup_dedup _
  have keptSet : kept.toFinset = (set.core.filter (candidates.contains ·)).toFinset :=
    List.toFinset_dedup
  have keptSub : kept.toFinset ⊆ set.core.toFinset := by
    rw [keptSet]
    intro i m
    simp only [List.mem_toFinset, List.mem_filter] at m ⊢
    exact m.1
  unfold updateCore at ok
  obtain ⟨p, pOk, ok⟩ := bind_ok.mp ok
  rw [pred] at pOk
  cases pOk
  obtain ⟨set', setOk, ok⟩ := bind_ok.mp ok
  rw [read] at setOk
  cases setOk
  obtain ⟨departed, departedOk, ok⟩ := bind_ok.mp ok
  -- The departed balance is the weight of the members that left.
  have departedEq : departed.toNat = leftWeight s set.core candidates := by
    unfold departedBalance at departedOk
    have sum := foldlM_addChecked _ 0 departed (arith_ok.mp departedOk)
    rw [sum, UInt64.toNat_zero, Nat.zero_add, ← List.sum_toFinset _ (List.nodup_dedup _)]
    unfold leftWeight weight
    congr 1
    ext i
    simp only [List.mem_toFinset, List.mem_dedup, List.mem_filter, Finset.mem_sdiff,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq]
  obtain ⟨leak, -, ok⟩ := bind_ok.mp ok
  have finalSet : ∀ c : List ValidatorIndex, (c.mergeSort (· ≤ ·)).toFinset = c.toFinset :=
    fun c => by ext i; simp [List.mem_mergeSort]
  cases leak
  · simp only [Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨churn, churnOk, ok⟩ := bind_ok.mp ok
    obtain ⟨b₁, b₁Ok, ok⟩ := bind_ok.mp ok
    obtain ⟨budget, budgetOk, ok⟩ := bind_ok.mp ok
    obtain ⟨⟨core, waiting⟩, admitOk, ok⟩ := bind_ok.mp ok
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨-, rfl⟩ := ok
    have b₁Eq := (addChecked_ok_iff.mp (arith_ok.mp b₁Ok)).2
    have budgetEq := (addChecked_ok_iff.mp (arith_ok.mp budgetOk)).2
    have churnEq : entryChurn config s = churn.toNat := by
      unfold entryChurn; rw [churnOk]
    -- The entrants: candidates outside the kept members, each once.
    have entrantsNodup : (getCoreEntrants s kept candidates).Nodup := by
      unfold getCoreEntrants
      exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup.filter _)
    have entrantsApart : ∀ j ∈ getCoreEntrants s kept candidates, j ∉ kept ∧ j ∉ kept.toFinset := by
      intro j m
      unfold getCoreEntrants at m
      simp only [List.mem_mergeSort, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at m
      exact ⟨m.2.1, by simpa using m.2.1⟩
    obtain ⟨added, displaced⟩ := admitEntrants_bound kept.toFinset
      (s.coreEntryBalance.toNat + churn.toNat + departed.toNat) _ _ _ admitOk keptNodup
      entrantsNodup entrantsApart (by rw [Finset.sdiff_self, Finset.sum_empty]; omega)
      (by rw [Finset.sdiff_self, Finset.sum_empty])
    rw [finalSet]
    have wider : (∑ i ∈ core.toFinset \ set.core.toFinset, weight s i) ≤
        (∑ i ∈ core.toFinset \ kept.toFinset, weight s i) :=
      Finset.sum_le_sum_of_subset (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) keptSub)
    -- An entrant is a candidate outside the kept members, so outside the old core.
    have fresh : core.toFinset \ kept.toFinset ⊆ core.toFinset \ set.core.toFinset := by
      intro i m
      obtain ⟨inCore, notKept⟩ := Finset.mem_sdiff.mp m
      refine Finset.mem_sdiff.mpr ⟨inCore, fun inOld => notKept ?_⟩
      rcases admitEntrants_mem _ _ _ admitOk i (List.mem_toFinset.mp inCore) with k | e
      · exact List.mem_toFinset.mpr k
      · unfold getCoreEntrants at e
        simp only [List.mem_mergeSort, List.mem_filter] at e
        rw [keptSet]
        simp only [List.mem_toFinset, List.mem_filter] at inOld ⊢
        exact ⟨inOld, List.contains_iff_mem.mpr e.1⟩
    have same := Nat.le_antisymm wider (Finset.sum_le_sum_of_subset fresh)
    rw [← keptSet, churnEq, ← departedEq, same]
    exact ⟨by omega, displaced⟩
  · simp only [↓reduceIte] at ok
    obtain ⟨_, -, ok⟩ := bind_ok.mp ok
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨-, rfl⟩ := ok
    rw [finalSet]
    have none : kept.toFinset \ set.core.toFinset = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr keptSub
    rw [none, Finset.sum_empty, ← keptSet, Finset.sdiff_self, Finset.sum_empty]
    exact ⟨Nat.zero_le _, Nat.le_refl _⟩

/-- A2′ on the protocol path, where `processAttestingSetUpdate` passes `getAttestingCandidates`.

Those candidates repeat no index when every registry position fits 64 bits (`RegistryIndexable`).

Without it a position wraps, two positions can name one index, and `core_turnover` does not apply.
-/
theorem core_turnover_of_indexable {rc : RingConfig} {s out : RingState preset}
    {epoch prev : Epoch} {set : AttestingSet} {final : List ValidatorIndex}
    (indexable : s.beacon.RegistryIndexable) (pred : arith (subChecked epoch 1) = .ok prev)
    (read : getAttestingSet s prev = .ok set)
    (ok : updateCore config rc s epoch (getAttestingCandidates s epoch) = .ok (out, final)) :
    (∑ i ∈ final.toFinset \ set.core.toFinset, weight s i) ≤
        s.coreEntryBalance.toNat + entryChurn config s +
          leftWeight s set.core (getAttestingCandidates s epoch) ∧
      (∑ i ∈ (set.core.filter ((getAttestingCandidates s epoch).contains ·)).toFinset \
          final.toFinset, weight s i) ≤
        (∑ i ∈ final.toFinset \ set.core.toFinset, weight s i) :=
  core_turnover (OrbitNodup.getAttestingCandidates_nodup indexable) pred read ok

/-! ## A3: common keys and quorum overlap under a slashable-pair premise -/

/-- A conditional vote certificate at a ring epoch, read at a ring state.

Its signers are a supermajority of the core of `epoch` under `w`.

The core is read through `getAttestingSet`.

The supermajority is over the core's weight, floored at one `EFFECTIVE_BALANCE_INCREMENT`.

That is how `get_total_core_balance` reads it (613c2731b).

Each signer's `vote` targets `checkpoint`; the ring epoch need not equal the target epoch.

The votes are not authenticated, and no FFG finalization is derived from the certificate.

Each signer is an attesting candidate at the state: active at `epoch` and not slashed. -/
structure Finalization (s : RingState preset) (epoch : Epoch) (w : ValidatorIndex → ℕ) where
  set : AttestingSet
  read : getAttestingSet s epoch = .ok set
  checkpoint : Checkpoint
  signers : Finset ValidatorIndex
  counted : signers ⊆ set.core.toFinset
  supermajority : 2 * max (∑ i ∈ set.core.toFinset, w i) preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
    3 * (∑ i ∈ signers, w i)
  vote : ValidatorIndex → AttestationData
  target : ∀ i ∈ signers, (vote i).target = checkpoint
  candidate : ∀ i ∈ signers, ∃ v, s.beacon.validators.data[i.toNat]? = some v ∧
    isActiveValidator v epoch = true ∧ v.slashed = false

/-- The counted set of a certificate: its set's core. -/
abbrev Finalization.stake {s : RingState preset} {epoch : Epoch} {w : ValidatorIndex → ℕ}
    (f : Finalization s epoch w) : Finset ValidatorIndex :=
  f.set.core.toFinset

/-- The supermajority without its floor. -/
theorem Finalization.super {s : RingState preset} {epoch : Epoch} {w : ValidatorIndex → ℕ}
    (f : Finalization s epoch w) : 2 * (∑ i ∈ f.stake, w i) ≤ 3 * (∑ i ∈ f.signers, w i) :=
  Nat.le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) f.supermajority

/-- Two attestation data that `isSlashableAttestationData` slashes, in either order. -/
def SlashablePair (a b : AttestationData) : Prop :=
  isSlashableAttestationData a b = true ∨ isSlashableAttestationData b a = true

/-- Two certificates for different checkpoints of one epoch make a double vote.

Each common signer voted for two targets of that epoch. -/
theorem double_vote {s₁ s₂ : RingState preset} {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    (sameEpoch : f₁.checkpoint.epoch = f₂.checkpoint.epoch)
    (conflict : f₁.checkpoint ≠ f₂.checkpoint) :
    ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i) := by
  intro i member
  obtain ⟨in₁, in₂⟩ := Finset.mem_inter.mp member
  have t₁ := f₁.target i in₁
  have t₂ := f₂.target i in₂
  have apart : f₁.vote i ≠ f₂.vote i := fun same =>
    conflict (t₁.symm.trans ((congrArg AttestationData.target same).trans t₂))
  left
  simp [isSlashableAttestationData, apart, t₁, t₂, sameEpoch]

/-- On a PQ segment from `X`, a validator that existed at `X` has its key of `X`.

Each step keeps the key of every validator of the registry before it (`KStep.kept`).
-/
theorem keyOf_eq_of_lt_size {x s : BeaconState preset .pq} {L L' : ValidatorIndex → Prop}
    (segment : KChain x s L L') {i : ValidatorIndex} (inX : i.toNat < x.validators.data.size) :
    keyOf s i = keyOf x i :=
  segment.keeps.kept i inX

/-- The quorum bound of two certificates, from the certificates alone.

Three times the common signers' weight bounds the first core's weight, less the unshared stake.

That stake counts twice where only the first core holds it, and once where only the second does.
-/
theorem quorum_bound {s₁ s₂ : RingState preset} {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w) :
    (∑ i ∈ f₁.stake, w i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, w i) +
      2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) + (∑ i ∈ f₂.stake \ f₁.stake, w i) := by
  have overlap := quorum_overlap w f₁.counted f₂.counted f₁.super f₂.super
  have split₁ := Finset.sum_inter_add_sum_sdiff f₁.stake f₂.stake w
  have split₂ := Finset.sum_inter_add_sum_sdiff f₂.stake f₁.stake w
  rw [Finset.inter_comm f₂.stake f₁.stake] at split₂
  simp only [Finalization.stake] at split₁ split₂ overlap ⊢
  omega

/-- A3: the conditional quorum lemma for two vote certificates over cores.

`conflict` assumes that every overlapping pair of votes is slashable.

It does not require the two checkpoints to conflict.

Both branches' PQ segments run from one common PQ state `X`, not a finalized checkpoint.

Each common signer existed at `X` (`inX`), so it has one key on both branches, its key in `X`.

It is legacy on neither branch: it is active at `e₁ ≥ F`, so K0 holds it off the first.

The two branches agree on the legacy indices of the registry of `X`.

Its two votes are a slashable pair.

Three times their weight bounds the first core's weight, less the stake the cores do not share.

That stake counts twice where only the first core holds it, and once where only the second does.
-/
theorem accountable_safety {x : BeaconState preset .pq} {s₁ s₂ : RingState preset}
    {e₁ e₂ F : Epoch} {w : ValidatorIndex → ℕ} {L₀ L₁ L₂ : ValidatorIndex → Prop}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    (branch₁ : KChain x s₁.beacon L₀ L₁) (branch₂ : KChain x s₂.beacon L₀ L₂)
    (exited : LegacyExited L₀ F x) (late : F.toNat ≤ e₁.toNat)
    -- The caller supplies that each common signer existed at `X`.
    (inX : ∀ i ∈ f₁.signers ∩ f₂.signers, i.toNat < x.validators.data.size)
    -- Every overlapping pair is slashable; the model has no FFG composition.
    (conflict : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i)) :
    (∀ i ∈ f₁.signers ∩ f₂.signers, keyOf s₁.beacon i = keyOf s₂.beacon i ∧
      keyOf s₁.beacon i = keyOf x i ∧ ((keyOf x i).isSome ∧ ¬ L₁ i ∧ ¬ L₂ i) ∧
      SlashablePair (f₁.vote i) (f₂.vote i)) ∧
    (∑ i ∈ f₁.stake, w i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, w i) +
      2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) + (∑ i ∈ f₂.stake \ f₁.stake, w i) := by
  refine ⟨fun i member => ?_, ?_⟩
  · have one := keyOf_eq_of_lt_size branch₁ (inX i member)
    have two := keyOf_eq_of_lt_size branch₂ (inX i member)
    obtain ⟨v, found, active, -⟩ := f₁.candidate i (Finset.mem_inter.mp member).1
    have some := keyOf_isSome_iff.mpr (inX i member)
    -- K0: the signer is active from `F` on, so it is not legacy on the first branch.
    have notL₁ : ¬ L₁ i := fun legacy =>
      branch₁.legacy_not_active exited legacy found active late
    -- Both branches read the legacy indices of the registry of `X` as `L₀` does.
    have notL₂ : ¬ L₂ i := fun legacy =>
      notL₁ ((branch₁.legacy_lt_size_iff (inX i member)).mpr
        ((branch₂.legacy_lt_size_iff (inX i member)).mp legacy))
    exact ⟨one.trans two.symm, one, ⟨some, notL₁, notL₂⟩, conflict i member⟩
  · exact quorum_bound f₁ f₂

/-- **A3 from the upgrade**, the form readers take: both branches run from the upgrade output.

The legacy set at `X = r.beacon` is `L₀ = upgradeLegacy (removeUnfinalizedPqRegistrations pre)`.

It is read on the filtered Heze state, as the upgrade reads it.

The ring upgrades `pre` to Izar and then to PQ, as the spec does.

`upgradeToPqRing_exited` discharges `LegacyExited` at the upgrade epoch `F = getCurrentEpoch pre`.

`late` and `inX` are A3's, read at `X = r.beacon`. -/
theorem accountable_safety_from_upgrade {config : Config} {rc : RingConfig}
    {pre : BeaconState preset .hegota} {r s₁ s₂ : RingState preset}
    {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ} {L₁ L₂ : ValidatorIndex → Prop}
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    {mid : BeaconState preset .izar} (izar : upgradeToIzarRing config pre = .ok mid)
    (ok : upgradeToPqRing config rc mid = .ok r)
    (branch₁ : KChain r.beacon s₁.beacon (upgradeLegacy (removeUnfinalizedPqRegistrations pre)) L₁)
    (branch₂ : KChain r.beacon s₂.beacon (upgradeLegacy (removeUnfinalizedPqRegistrations pre)) L₂)
    (late : (getCurrentEpoch pre).toNat ≤ e₁.toNat)
    (inX : ∀ i ∈ f₁.signers ∩ f₂.signers, i.toNat < r.beacon.validators.data.size)
    (conflict : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i)) :
    (∀ i ∈ f₁.signers ∩ f₂.signers, keyOf s₁.beacon i = keyOf s₂.beacon i ∧
      keyOf s₁.beacon i = keyOf r.beacon i ∧ ((keyOf r.beacon i).isSome ∧ ¬ L₁ i ∧ ¬ L₂ i) ∧
      SlashablePair (f₁.vote i) (f₂.vote i)) ∧
    (∑ i ∈ f₁.stake, w i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, w i) +
      2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) + (∑ i ∈ f₂.stake \ f₁.stake, w i) :=
  accountable_safety f₁ f₂ branch₁ branch₂ (upgradeToPqRing_exited izar ok) late inX conflict

/-- A sum over a union is at most the sum of the two sums. -/
private theorem sum_union_le (w : ValidatorIndex → ℕ) (a b : Finset ValidatorIndex) :
    (∑ i ∈ a ∪ b, w i) ≤ (∑ i ∈ a, w i) + (∑ i ∈ b, w i) := by
  have := Finset.sum_union_inter (s₁ := a) (s₂ := b) (f := w)
  omega

/-- The conditional quorum lemma over one update, weighed at the state that holds the first core.

The second core is the core that `updateCore` computed from that state.

The first core's weight is then at most three times the common signers' weight, plus the rest.

The rest is five times the weight that left the first core (`leftWeight`) and three entry budgets.

An entry budget is the accumulated entry balance plus the core entry churn.

Twice the weight that left counts the members gone.

The displaced members weigh at most what entered, which A2′ bounds by one budget and that weight.

The displaced members count twice and the entrants once, so three times A2′'s bound covers both.
-/
theorem accountable_safety_next {rc : RingConfig}
    {s s₂ out : RingState preset} {epoch prev : Epoch} {candidates final : List ValidatorIndex}
    (f₁ : Finalization s prev (weight s)) (f₂ : Finalization s₂ epoch (weight s))
    (nodup : candidates.Nodup) (pred : arith (subChecked epoch 1) = .ok prev)
    (update : updateCore config rc s epoch candidates = .ok (out, final))
    (written : f₂.set.core = final) :
    (∑ i ∈ f₁.stake, weight s i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, weight s i) +
      5 * leftWeight s f₁.set.core candidates +
      3 * (s.coreEntryBalance.toNat + entryChurn config s) := by
  obtain ⟨added, displaced⟩ := core_turnover nodup pred f₁.read update
  have bound := quorum_bound f₁ f₂
  simp only [Finalization.stake] at bound ⊢
  rw [written] at bound
  -- The old members the new core lacks left the candidates, or were displaced.
  have lost : (∑ i ∈ f₁.set.core.toFinset \ final.toFinset, weight s i) ≤
      leftWeight s f₁.set.core candidates +
      (∑ i ∈ (f₁.set.core.filter (candidates.contains ·)).toFinset \ final.toFinset,
        weight s i) := by
    unfold leftWeight
    calc _ ≤ ∑ i ∈ (f₁.set.core.toFinset \ (f₁.set.core.filter (candidates.contains ·)).toFinset) ∪
          ((f₁.set.core.filter (candidates.contains ·)).toFinset \ final.toFinset), weight s i := by
          apply Finset.sum_le_sum_of_subset
          intro i member
          simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_filter]
            at member ⊢
          by_cases kept : candidates.contains i = true
          · exact .inr ⟨⟨member.1, kept⟩, member.2⟩
          · exact .inl ⟨member.1, fun h => kept h.2⟩
      _ ≤ _ := sum_union_le _ _ _
  omega

/-- `accountable_safety_next` on the protocol path, where `updateCore` reads the candidates.

They are `getAttestingCandidates`, at a state whose registry positions fit 64 bits. -/
theorem accountable_safety_next_of_indexable {rc : RingConfig}
    {s s₂ out : RingState preset} {epoch prev : Epoch} {final : List ValidatorIndex}
    (f₁ : Finalization s prev (weight s)) (f₂ : Finalization s₂ epoch (weight s))
    (indexable : s.beacon.RegistryIndexable) (pred : arith (subChecked epoch 1) = .ok prev)
    (update : updateCore config rc s epoch (getAttestingCandidates s epoch) = .ok (out, final))
    (written : f₂.set.core = final) :
    (∑ i ∈ f₁.stake, weight s i) ≤ 3 * (∑ i ∈ f₁.signers ∩ f₂.signers, weight s i) +
      5 * leftWeight s f₁.set.core (getAttestingCandidates s epoch) +
      3 * (s.coreEntryBalance.toNat + entryChurn config s) :=
  accountable_safety_next f₁ f₂ (OrbitNodup.getAttestingCandidates_nodup indexable) pred update
    written

/-! ## A4: Byzantine stake as a premise -/

/-- A4: below A3's bound, not every common signer of two certificates votes a slashable pair.

Every validator outside the Byzantine set never signs a slashable pair.

The Byzantine set ranges over every index, the orbit included. -/
theorem no_conflict_of_byzantine {s₁ s₂ : RingState preset}
    {e₁ e₂ : Epoch} {w : ValidatorIndex → ℕ} (byzantine : Finset ValidatorIndex)
    (f₁ : Finalization s₁ e₁ w) (f₂ : Finalization s₂ e₂ w)
    (honest : ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i) →
      i ∈ byzantine)
    (bounded : 3 * (∑ i ∈ byzantine, w i) + 2 * (∑ i ∈ f₁.stake \ f₂.stake, w i) +
      (∑ i ∈ f₂.stake \ f₁.stake, w i) < (∑ i ∈ f₁.stake, w i)) :
    ¬ ∀ i ∈ f₁.signers ∩ f₂.signers, SlashablePair (f₁.vote i) (f₂.vote i) := by
  intro conflict
  have bound := quorum_bound f₁ f₂
  have within : (∑ i ∈ f₁.signers ∩ f₂.signers, w i) ≤ (∑ i ∈ byzantine, w i) :=
    Finset.sum_le_sum_of_subset fun i member => honest i member (conflict i member)
  omega

end EthLib.Consensus.Ring.AccountableSafety
