module

import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stake

The consensus models weigh a set of validators by the sum of their stakes.

The stake of each validator is a natural number.

Along a sequence of sets, the stake that joins or leaves is at most the sum over the steps.

A quorum under one stake function stays a quorum under another, up to the change between them.

A bound on the Byzantine validators caps the fraction of the stake that they hold.
-/

@[expose] public section

namespace EthLib.Consensus.Models

variable {ν : Type*}

/-- The total stake of a set of validators. -/
def stake (w : ν → ℕ) (S : Finset ν) : ℕ :=
  ∑ v ∈ S, w v

variable {w : ν → ℕ}

@[simp]
theorem stake_empty : stake w ∅ = 0 :=
  Finset.sum_empty

/-- Two stake functions that agree on a set give it the same stake. -/
theorem stake_congr {w' : ν → ℕ} {S : Finset ν} (agree : ∀ v ∈ S, w v = w' v) :
    stake w S = stake w' S :=
  Finset.sum_congr rfl agree

theorem stake_mono {S T : Finset ν} (h : S ⊆ T) : stake w S ≤ stake w T :=
  Finset.sum_le_sum_of_subset h

theorem stake_union_le [DecidableEq ν] (S T : Finset ν) :
    stake w (S ∪ T) ≤ stake w S + stake w T := by
  have hsum : stake w (S ∪ T) + stake w (S ∩ T) = stake w S + stake w T :=
    Finset.sum_union_inter
  omega

/-- The honest stake left after a removal keeps two thirds of the active stake and a margin.

Assume `removed` bounds the honest stake removed, and the bound holds with three times it added. -/
theorem two_mul_stake_add_le_three_mul_stake_sdiff [DecidableEq ν]
    {honest active excluded : Finset ν} {margin removed : ℕ}
    (removedLe : stake w (honest ∩ excluded) ≤ removed)
    -- Assume twice the active stake, the margin and three removals fit three honest stakes.
    (strong : 2 * stake w active + margin + 3 * removed ≤ 3 * stake w honest) :
    2 * stake w active + margin ≤ 3 * stake w (honest \ excluded) := by
  -- The honest set splits into what the removal takes and what stays.
  have split := Finset.sum_inter_add_sum_sdiff honest excluded w
  unfold stake at *
  omega

/-- A set and what it lacks of another weigh as much as the other and what it lacks of the set. -/
theorem stake_add_stake_sdiff [DecidableEq ν] (s t : Finset ν) :
    stake w s + stake w (t \ s) = stake w t + stake w (s \ t) := by
  -- Both sides weigh the union of the two sets.
  have hs : stake w (s ∪ t) = stake w s + stake w (t \ s) := by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Finset.sum_union Finset.disjoint_sdiff
  have ht : stake w (s ∪ t) = stake w t + stake w (s \ t) := by
    rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union]
    exact Finset.sum_union Finset.disjoint_sdiff
  rw [← hs, ht]

/-- Along a sequence of sets, the change since the first set is at most the change of each step.

The change counts the stake that joins once and the stake that leaves twice.

A member of the last set outside the first joined at some step.

A member of the first set outside the last left at some step. -/
theorem stake_sdiff_add_two_mul_le [DecidableEq ν] (S : ℕ → Finset ν) {d : ℕ} :
    ∀ {n : ℕ}, (∀ i < n, stake w (S (i + 1) \ S i) + 2 * stake w (S i \ S (i + 1)) ≤ d) →
      stake w (S n \ S 0) + 2 * stake w (S 0 \ S n) ≤ n * d
  | 0, _ => by simp [stake]
  | n + 1, h => by
    have before := stake_sdiff_add_two_mul_le (n := n) S fun i hi => h i (by omega)
    have last := h n (by omega)
    have joined := (stake_mono (w := w) (sdiff_triangle (S (n + 1)) (S n) (S 0))).trans
      (stake_union_le _ _)
    have left := (stake_mono (w := w) (sdiff_triangle (S 0) (S n) (S (n + 1)))).trans
      (stake_union_le _ _)
    have : (n + 1) * d = n * d + d := Nat.succ_mul n d
    omega

/-- The change from weights `w₀` to weights `w` on a set.

It counts the weight that the validators of the set gain once and the weight they lose twice.

It is zero when the two weights agree on the set. -/
def weightChange (w₀ w : ν → ℕ) (S : Finset ν) : ℕ :=
  stake (fun v => w v - w₀ v) S + 2 * stake (fun v => w₀ v - w v) S

theorem weightChange_eq_zero {w₀ : ν → ℕ} {S : Finset ν} (agree : ∀ v ∈ S, w₀ v = w v) :
    weightChange w₀ w S = 0 := by
  have gain : stake (fun v => w v - w₀ v) S = 0 :=
    Finset.sum_eq_zero fun v member => by rw [agree v member, Nat.sub_self]
  have loss : stake (fun v => w₀ v - w v) S = 0 :=
    Finset.sum_eq_zero fun v member => by rw [agree v member, Nat.sub_self]
  simp [weightChange, gain, loss]

@[simp]
theorem weightChange_self (S : Finset ν) : weightChange w w S = 0 :=
  weightChange_eq_zero fun _ _ => rfl

/-- A quorum under weights `w` is a quorum under weights `w₀`, up to the change of the weights.

The bound overcounts: it also charges the loss of a member of the quorum. -/
theorem two_mul_stake_le_add_weightChange {w₀ : ν → ℕ} {L A : Finset ν} {a : ℕ} (hA : A ⊆ L)
    -- The quorum `A` of `L` holds two thirds of the stake of `L` under `w`, up to a slack `a`.
    (h : 2 * stake w L ≤ 3 * stake w A + a) :
    -- Under `w₀` the slack grows by the change from `w₀` to `w` on `L`.
    --
    -- A gain counts once and a loss twice, as for a validator that joins or leaves the set.
    2 * stake w₀ L ≤ 3 * stake w₀ A + weightChange w₀ w L + a := by
  -- Pointwise, `w + (w₀ - w) = w₀ + (w - w₀)` and `w ≤ w₀ + (w - w₀)`.
  have hL : stake w L + stake (fun v => w₀ v - w v) L =
      stake w₀ L + stake (fun v => w v - w₀ v) L := by
    simp only [stake, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by omega
  have hA' : stake w A ≤ stake w₀ A + stake (fun v => w v - w₀ v) A := by
    simp only [stake, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by omega
  have hgain := stake_mono (w := fun v => w v - w₀ v) hA
  unfold weightChange
  omega

/-- Two quorums up to slacks of two validator sets share stake, up to the change between them. -/
theorem two_mul_stake_le_stake_inter_add_slack [DecidableEq ν] {L R A B : Finset ν}
    -- The stake of `L \ V₀` and `V₀ \ R` measures the change against any reference set `V₀`.
    (V₀ : Finset ν) {a b : ℕ}
    -- The quorum `A` is a subset of `L`.
    (hA : A ⊆ L)
    -- The quorum `B` is a subset of `R`.
    (hB : B ⊆ R)
    -- The quorum `A` holds two thirds of the stake of `L`, up to a slack `a`.
    (hA' : 2 * stake w L ≤ 3 * stake w A + a)
    -- The quorum `B` holds two thirds of the stake of `R`, up to a slack `b`.
    (hB' : 2 * stake w R ≤ 3 * stake w B + b) :
    -- Twice the stake of `L` is at most a sum: three times the stake of `A ∩ B`, and that of `R`.
    2 * stake w L ≤ 3 * stake w (A ∩ B) + stake w R +
      -- The sum adds three times the stake of `L \ V₀` and `V₀ \ R`, the change between the sets.
      3 * (stake w (L \ V₀) + stake w (V₀ \ R)) +
      -- Each slack counts once; with none, it is thrice the bound in the Gasper Theorem 8.3 proof.
      (a + b) := by
  have hsum : stake w (A ∪ B) + stake w (A ∩ B) = stake w A + stake w B :=
    Finset.sum_union_inter
  -- A validator of `L` outside `R` either joined after `V₀` or left `V₀` before `R`.
  have hsub : A ∪ B ⊆ (R ∪ L \ V₀) ∪ V₀ \ R := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_sdiff] at hv ⊢
    rcases hv with hv | hv
    · have := hA hv
      by_cases hR : v ∈ R <;> by_cases h₀ : v ∈ V₀ <;> tauto
    · exact .inl (.inl (hB hv))
  have hle := (stake_mono (w := w) hsub).trans
    ((stake_union_le _ _).trans (Nat.add_le_add_right (stake_union_le _ _) _))
  omega

/-- Two quorums of two validator sets share stake, up to the change between the two sets.

The quorum `A` holds two thirds of the stake of `L`, and `B` two thirds of the stake of `R`.

The stake of `L \ V₀` and `V₀ \ R` measures that change against any reference set `V₀`.

This is the bound in the proof of Gasper Theorem 8.3, times three. -/
theorem two_mul_stake_le_stake_inter_add [DecidableEq ν] {L R A B : Finset ν} (V₀ : Finset ν)
    (hA : A ⊆ L) (hB : B ⊆ R) (hA' : 2 * stake w L ≤ 3 * stake w A)
    (hB' : 2 * stake w R ≤ 3 * stake w B) :
    2 * stake w L ≤
      3 * stake w (A ∩ B) + stake w R + 3 * (stake w (L \ V₀) + stake w (V₀ \ R)) := by
  simpa using two_mul_stake_le_stake_inter_add_slack (a := 0) (b := 0) V₀ hA hB hA' hB'

/-- Two sets of validators of `V`, each with two thirds of its stake, share one third of it. -/
theorem stake_inter [DecidableEq ν] {V A B : Finset ν} (hA : A ⊆ V) (hB : B ⊆ V)
    (hA' : 2 * stake w V ≤ 3 * stake w A) (hB' : 2 * stake w V ≤ 3 * stake w B) :
    stake w V ≤ 3 * stake w (A ∩ B) := by
  have h := two_mul_stake_le_stake_inter_add V hA hB hA' hB'
  simp only [Finset.sdiff_self, stake, Finset.sum_empty] at h
  simp only [stake]
  omega

/-- The weight `w v` inside `S`, and zero outside it. -/
def supported [DecidableEq ν] (S : Finset ν) (w : ν → ℕ) (v : ν) : ℕ :=
  if v ∈ S then w v else 0

/-- A weight supported on `S` gives a set the stake of its part inside `S`. -/
theorem stake_supported [DecidableEq ν] (S T : Finset ν) :
    stake (supported S w) T = stake w (T ∩ S) := by
  unfold stake supported
  rw [Finset.sum_ite_mem]

private theorem sum_supported [DecidableEq ν] (S U : Finset ν) (w : ν → ℕ)
    (inside : S ⊆ U) : (∑ v ∈ U, supported S w v) = stake w S := by
  unfold stake
  rw [← Finset.sum_subset inside]
  · exact Finset.sum_congr rfl (fun v hv => by simp [supported, hv])
  · intro v _ hv
    simp [supported, hv]

/-- Transfer two quorums together, excluding accountable validators from the weight loss. -/
theorem stake_le_accountable_add_change [DecidableEq ν]
    -- The sets `reference`, `accountable`, `active₁`, `active₂`, `s₁`, `s₂`, `q₁` and `q₂`.
    (reference active₁ active₂ s₁ s₂ q₁ q₂ accountable : Finset ν)
    -- Weights `old w₁ w₂`, and bounds `loss₁ loss₂ gain₁ gain₂ outside₁ outside₂`.
    (old w₁ w₂ : ν → ℕ) (loss₁ loss₂ gain₁ gain₂ outside₁ outside₂ : ℕ)
    -- The first active set is inside the first support.
    (activeInside₁ : active₁ ⊆ s₁)
    -- The second active set is inside the second support.
    (activeInside₂ : active₂ ⊆ s₂)
    -- The first quorum is inside the first support.
    (votersInside₁ : q₁ ⊆ s₁)
    -- The second quorum is inside the second support.
    (votersInside₂ : q₂ ⊆ s₂)
    -- The first quorum holds two thirds of the first active stake, under `w₁`.
    (quorum₁ : 2 * stake w₁ active₁ ≤ 3 * stake w₁ q₁)
    -- The second quorum holds two thirds of the second active stake, under `w₂`.
    (quorum₂ : 2 * stake w₂ active₂ ≤ 3 * stake w₂ q₂)
    -- Each validator in both quorums is accountable.
    (overlap : q₁ ∩ q₂ ⊆ accountable)
    -- The reference outside the accountable set loses at most `loss₁` of old weight in `s₁`.
    (lossOne : (∑ k ∈ reference \ accountable, (old k - supported s₁ w₁ k)) ≤ loss₁)
    -- The same part of the reference loses at most `loss₂` of old weight in `s₂`.
    (lossTwo : (∑ k ∈ reference \ accountable, (old k - supported s₂ w₂ k)) ≤ loss₂)
    -- The weight that `s₁` gains over the old weight on the reference is at most `gain₁`.
    (gainOne : (∑ k ∈ s₁, (w₁ k - supported reference old k)) ≤ gain₁)
    -- The weight that `s₂` gains over the old weight on the reference is at most `gain₂`.
    (gainTwo : (∑ k ∈ s₂, (w₂ k - supported reference old k)) ≤ gain₂)
    -- The stake of `s₁` outside the first active set is at most `outside₁`.
    (outsideOne : stake w₁ (s₁ \ active₁) ≤ outside₁)
    -- The stake of `s₂` outside the second active set is at most `outside₂`.
    (outsideTwo : stake w₂ (s₂ \ active₂) ≤ outside₂) :
    -- The old stake of the reference is at most three times its accountable stake, plus a slack.
    stake old reference ≤ 3 * stake old (reference ∩ accountable) +
      -- The slack is twice the losses, plus the gains, plus twice the stake outside.
      2 * (loss₁ + loss₂) + (gain₁ + gain₂) + 2 * (outside₁ + outside₂) := by
  let u := reference ∪ s₁ ∪ s₂
  have refU : reference ⊆ u := by intro k hk; simp [u, hk]
  have oneU : s₁ ⊆ u := by intro k hk; simp [u, hk]
  have twoU : s₂ ⊆ u := by intro k hk; simp [u, hk]
  -- Factor the voter and denominator memberships out of the reference-weight arithmetic.
  have voter_le (q s : Finset ν) (w : ν → ℕ) (inside : q ⊆ s) (k : ν) :
      supported q w k ≤ supported s w k := by
    by_cases h : k ∈ q
    · simp [supported, h, inside h]
    · simp [supported, h]
  have sub_supported (s t : Finset ν) (w v : ν → ℕ) (k : ν) :
      supported s (fun k => w k - supported t v k) k =
        supported s w k - supported t v k := by
    by_cases h : k ∈ s <;> simp [supported, h]
  have localBound : ∀ k, supported reference old k +
      3 * supported q₁ w₁ k + 3 * supported q₂ w₂ k ≤
      3 * supported (reference ∩ accountable) old k +
        2 * supported (reference \ accountable) (fun k => old k - supported s₁ w₁ k) k +
        2 * supported (reference \ accountable) (fun k => old k - supported s₂ w₂ k) k +
        supported s₁ (fun k => w₁ k - supported reference old k) k +
        supported s₂ (fun k => w₂ k - supported reference old k) k +
        2 * supported s₁ w₁ k + 2 * supported s₂ w₂ k := by
    intro k
    have le₁ := voter_le q₁ s₁ w₁ votersInside₁ k
    have le₂ := voter_le q₂ s₂ w₂ votersInside₂ k
    have exclusive : k ∉ accountable →
        supported q₁ w₁ k + supported q₂ w₂ k ≤
          max (supported s₁ w₁ k) (supported s₂ w₂ k) := by
      intro notBad
      have disjoint : ¬(k ∈ q₁ ∧ k ∈ q₂) := fun h =>
        notBad (overlap (Finset.mem_inter.mpr h))
      by_cases h₁ : k ∈ q₁
      · have h₂ : k ∉ q₂ := fun h => disjoint ⟨h₁, h⟩
        simpa only [supported, h₂, ↓reduceIte, Nat.add_zero] using
          le₁.trans (le_max_left _ _)
      · simpa only [supported, h₁, ↓reduceIte, Nat.zero_add] using
          le₂.trans (le_max_right _ _)
    rw [sub_supported s₁ reference, sub_supported s₂ reference]
    by_cases hb : k ∈ accountable
    · by_cases hr : k ∈ reference <;>
        simp only [supported, Finset.mem_inter, Finset.mem_sdiff, hb, hr,
          and_true, not_true_eq_false, and_false, ↓reduceIte]
          at le₁ le₂ ⊢ <;> omega
    · have bound := exclusive hb
      by_cases hr : k ∈ reference <;>
        simp only [supported, Finset.mem_inter, Finset.mem_sdiff, hb, hr,
          and_false, not_false_eq_true, and_true, ↓reduceIte]
          at bound ⊢ <;> omega
  have total := Finset.sum_le_sum (s := u) (fun k _ => localBound k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  rw [sum_supported reference u old refU,
    sum_supported q₁ u w₁ (votersInside₁.trans oneU),
    sum_supported q₂ u w₂ (votersInside₂.trans twoU),
    sum_supported (reference ∩ accountable) u old (Finset.inter_subset_left.trans refU),
    sum_supported (reference \ accountable) u _ (Finset.sdiff_subset.trans refU),
    sum_supported (reference \ accountable) u _ (Finset.sdiff_subset.trans refU),
    sum_supported s₁ u _ oneU, sum_supported s₂ u _ twoU,
    sum_supported s₁ u w₁ oneU, sum_supported s₂ u w₂ twoU] at total
  have split₁ : stake w₁ active₁ + stake w₁ (s₁ \ active₁) = stake w₁ s₁ :=
    (stake_add_stake_sdiff (w := w₁) active₁ s₁).trans (by
      simp [Finset.sdiff_eq_empty_iff_subset.mpr activeInside₁])
  have split₂ : stake w₂ active₂ + stake w₂ (s₂ \ active₂) = stake w₂ s₂ :=
    (stake_add_stake_sdiff (w := w₂) active₂ s₂).trans (by
      simp [Finset.sdiff_eq_empty_iff_subset.mpr activeInside₂])
  unfold stake at *
  dsimp only at *
  omega

/-- `stake_le_accountable_add_change_credited`, with no outside charge for accountable non-voters.

A key of `s₁` outside `active₁` is charged twice only if it votes in `q₁` or is not accountable.

An accountable key that does not vote there is paid by its accountable charge. -/
theorem stake_le_accountable_add_change_credited_voting [DecidableEq ν]
    (reference active₁ active₂ s₁ s₂ q₁ q₂ accountable : Finset ν)
    (old w₁ w₂ : ν → ℕ) (loss₁ loss₂ gain₁ gain₂ outside₁ outside₂ : ℕ)
    (activeInside₁ : active₁ ⊆ s₁) (activeInside₂ : active₂ ⊆ s₂)
    (votersInside₁ : q₁ ⊆ s₁) (votersInside₂ : q₂ ⊆ s₂)
    (quorum₁ : 2 * stake w₁ active₁ ≤ 3 * stake w₁ q₁)
    (quorum₂ : 2 * stake w₂ active₂ ≤ 3 * stake w₂ q₂)
    (overlap : q₁ ∩ q₂ ⊆ accountable)
    (lossOne : (∑ k ∈ reference \ accountable, (old k - supported s₁ w₁ k)) ≤ loss₁)
    (lossTwo : (∑ k ∈ reference \ accountable, (old k - supported s₂ w₂ k)) ≤ loss₂)
    (gainOne : (∑ k ∈ s₁, (w₁ k - supported reference old k)) ≤ gain₁)
    (gainTwo : (∑ k ∈ s₂, (w₂ k - supported reference old k)) ≤ gain₂)
    (outsideOne : stake w₁ ((s₁ \ active₁) \ (accountable \ q₁)) ≤ outside₁)
    (outsideTwo : stake w₂ ((s₂ \ active₂) \ (accountable \ q₂)) ≤ outside₂) :
    stake old reference +
        -- Three times the fall of each quorum's voters outside the accountable set.
        3 * ((∑ k ∈ (reference ∩ q₁) \ accountable, (old k - w₁ k)) +
          ∑ k ∈ (reference ∩ q₂) \ accountable, (old k - w₂ k)) +
        -- Once the fall of each quorum's accountable voters.
        ((∑ k ∈ reference ∩ q₁ ∩ accountable, (old k - w₁ k)) +
          ∑ k ∈ reference ∩ q₂ ∩ accountable, (old k - w₂ k)) ≤
      3 * stake old (reference ∩ accountable) +
        2 * (loss₁ + loss₂) + (gain₁ + gain₂) + 2 * (outside₁ + outside₂) := by
  let u := reference ∪ s₁ ∪ s₂
  have refU : reference ⊆ u := by intro k hk; simp [u, hk]
  have oneU : s₁ ⊆ u := by intro k hk; simp [u, hk]
  have twoU : s₂ ⊆ u := by intro k hk; simp [u, hk]
  -- At a key, one quorum's vote and credited falls fit in the reference weight and its charges.
  --
  -- At a key that is neither accountable nor a voter, the charges pay the reference weight twice.
  have side (q s active : Finset ν) (w : ν → ℕ) (votersInside : q ⊆ s) (k : ν) :
      let vote := 3 * supported q w k +
        3 * supported ((reference ∩ q) \ accountable) (fun k => old k - w k) k +
        supported (reference ∩ q ∩ accountable) (fun k => old k - w k) k
      let charge := 2 * supported (reference \ accountable) (fun k => old k - supported s w k) k +
        supported s (fun k => w k - supported reference old k) k +
        2 * supported (active ∪ (s \ active) \ (accountable \ q)) w k
      vote ≤ supported reference old k + charge ∧
        (k ∉ accountable → k ∉ q → vote + 2 * supported reference old k ≤ charge) := by
    by_cases hq : k ∈ q <;> by_cases hs : k ∈ s <;> by_cases ha : k ∈ active <;>
      by_cases hb : k ∈ accountable <;> by_cases hr : k ∈ reference <;>
      first
      | exact absurd (votersInside hq) hs
      | simp only [supported, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, hq, hs, ha, hb,
          hr, and_true, and_false, or_true, or_false, not_true_eq_false, not_false_eq_true,
          true_implies, false_implies, ↓reduceIte]
        omega
  -- The credited per-key inequality, from the two quorums.
  have localBound : ∀ k, supported reference old k +
      3 * supported q₁ w₁ k + 3 * supported q₂ w₂ k +
      3 * supported ((reference ∩ q₁) \ accountable) (fun k => old k - w₁ k) k +
      3 * supported ((reference ∩ q₂) \ accountable) (fun k => old k - w₂ k) k +
      supported (reference ∩ q₁ ∩ accountable) (fun k => old k - w₁ k) k +
      supported (reference ∩ q₂ ∩ accountable) (fun k => old k - w₂ k) k ≤
      3 * supported (reference ∩ accountable) old k +
        2 * supported (reference \ accountable) (fun k => old k - supported s₁ w₁ k) k +
        2 * supported (reference \ accountable) (fun k => old k - supported s₂ w₂ k) k +
        supported s₁ (fun k => w₁ k - supported reference old k) k +
        supported s₂ (fun k => w₂ k - supported reference old k) k +
        2 * supported (active₁ ∪ (s₁ \ active₁) \ (accountable \ q₁)) w₁ k +
        2 * supported (active₂ ∪ (s₂ \ active₂) \ (accountable \ q₂)) w₂ k := by
    intro k
    obtain ⟨one, oneOut⟩ := side q₁ s₁ active₁ w₁ votersInside₁ k
    obtain ⟨two, twoOut⟩ := side q₂ s₂ active₂ w₂ votersInside₂ k
    by_cases hb : k ∈ accountable
    · have both : supported (reference ∩ accountable) old k = supported reference old k := by
        simp [supported, hb]
      omega
    · -- Outside the accountable set the key votes in at most one quorum.
      by_cases h₁ : k ∈ q₁
      · have := twoOut hb fun h₂ => hb (overlap (Finset.mem_inter.mpr ⟨h₁, h₂⟩))
        omega
      · have := oneOut hb h₁
        omega
  have total := Finset.sum_le_sum (s := u) (fun k _ => localBound k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  have refQ₁ : (reference ∩ q₁) \ accountable ⊆ u :=
    Finset.sdiff_subset.trans (Finset.inter_subset_left.trans refU)
  have refQ₂ : (reference ∩ q₂) \ accountable ⊆ u :=
    Finset.sdiff_subset.trans (Finset.inter_subset_left.trans refU)
  have accQ₁ : reference ∩ q₁ ∩ accountable ⊆ u :=
    Finset.inter_subset_left.trans (Finset.inter_subset_left.trans refU)
  have accQ₂ : reference ∩ q₂ ∩ accountable ⊆ u :=
    Finset.inter_subset_left.trans (Finset.inter_subset_left.trans refU)
  rw [sum_supported reference u old refU,
    sum_supported q₁ u w₁ (votersInside₁.trans oneU),
    sum_supported q₂ u w₂ (votersInside₂.trans twoU),
    sum_supported _ u _ refQ₁, sum_supported _ u _ refQ₂,
    sum_supported _ u _ accQ₁, sum_supported _ u _ accQ₂,
    sum_supported (reference ∩ accountable) u old (Finset.inter_subset_left.trans refU),
    sum_supported (reference \ accountable) u _ (Finset.sdiff_subset.trans refU),
    sum_supported (reference \ accountable) u _ (Finset.sdiff_subset.trans refU),
    sum_supported s₁ u _ oneU, sum_supported s₂ u _ twoU,
    sum_supported _ u w₁ (Finset.union_subset (activeInside₁.trans oneU)
      ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans oneU)),
    sum_supported _ u w₂ (Finset.union_subset (activeInside₂.trans twoU)
      ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans twoU))] at total
  -- The kept set is the active set and the charged outside keys, which are apart.
  have split₁ : stake w₁ (active₁ ∪ (s₁ \ active₁) \ (accountable \ q₁)) =
      stake w₁ active₁ + stake w₁ ((s₁ \ active₁) \ (accountable \ q₁)) :=
    Finset.sum_union (Finset.disjoint_left.mpr fun k inA inO =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp inO).1).2 inA)
  have split₂ : stake w₂ (active₂ ∪ (s₂ \ active₂) \ (accountable \ q₂)) =
      stake w₂ active₂ + stake w₂ ((s₂ \ active₂) \ (accountable \ q₂)) :=
    Finset.sum_union (Finset.disjoint_left.mpr fun k inA inO =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp inO).1).2 inA)
  unfold stake at *
  dsimp only at *
  omega

/-- `stake_le_accountable_add_change`, crediting the falls of each quorum's own voters.

A voter outside the accountable set takes three times its fall, and an accountable voter once.

Only the falls of non-voters can keep the two quorums apart. -/
theorem stake_le_accountable_add_change_credited [DecidableEq ν]
    (reference active₁ active₂ s₁ s₂ q₁ q₂ accountable : Finset ν)
    (old w₁ w₂ : ν → ℕ) (loss₁ loss₂ gain₁ gain₂ outside₁ outside₂ : ℕ)
    (activeInside₁ : active₁ ⊆ s₁) (activeInside₂ : active₂ ⊆ s₂)
    (votersInside₁ : q₁ ⊆ s₁) (votersInside₂ : q₂ ⊆ s₂)
    (quorum₁ : 2 * stake w₁ active₁ ≤ 3 * stake w₁ q₁)
    (quorum₂ : 2 * stake w₂ active₂ ≤ 3 * stake w₂ q₂)
    (overlap : q₁ ∩ q₂ ⊆ accountable)
    (lossOne : (∑ k ∈ reference \ accountable, (old k - supported s₁ w₁ k)) ≤ loss₁)
    (lossTwo : (∑ k ∈ reference \ accountable, (old k - supported s₂ w₂ k)) ≤ loss₂)
    (gainOne : (∑ k ∈ s₁, (w₁ k - supported reference old k)) ≤ gain₁)
    (gainTwo : (∑ k ∈ s₂, (w₂ k - supported reference old k)) ≤ gain₂)
    (outsideOne : stake w₁ (s₁ \ active₁) ≤ outside₁)
    (outsideTwo : stake w₂ (s₂ \ active₂) ≤ outside₂) :
    stake old reference +
        -- Three times the fall of each quorum's voters outside the accountable set.
        3 * ((∑ k ∈ (reference ∩ q₁) \ accountable, (old k - w₁ k)) +
          ∑ k ∈ (reference ∩ q₂) \ accountable, (old k - w₂ k)) +
        -- Once the fall of each quorum's accountable voters.
        ((∑ k ∈ reference ∩ q₁ ∩ accountable, (old k - w₁ k)) +
          ∑ k ∈ reference ∩ q₂ ∩ accountable, (old k - w₂ k)) ≤
      3 * stake old (reference ∩ accountable) +
        2 * (loss₁ + loss₂) + (gain₁ + gain₂) + 2 * (outside₁ + outside₂) :=
  stake_le_accountable_add_change_credited_voting reference active₁ active₂ s₁ s₂ q₁ q₂ accountable
    old w₁ w₂ loss₁ loss₂ gain₁ gain₂ outside₁ outside₂ activeInside₁ activeInside₂
    votersInside₁ votersInside₂ quorum₁ quorum₂ overlap lossOne lossTwo gainOne gainTwo
    ((stake_mono Finset.sdiff_subset).trans outsideOne)
    ((stake_mono Finset.sdiff_subset).trans outsideTwo)

/-- A quorum bounds the stake of the reference keys that stay in the denominator and do not vote.

`Q` holds two thirds of the current set `cur`, by the weights `w`.

The non-voters are `(reference ∩ cur) \ Q`, and their stake is read by `old`.

Three times their stake is then at most the reference stake plus three allowances.

The allowances: twice their falls, the voters' gains in `cur`, and three times the outside voters.

They hold at most a third only without those allowances.

In `QuorumCreditControl.quorum_tight` they hold 30 of 60. -/
theorem three_mul_nonvoters_le [DecidableEq ν] (reference cur Q : Finset ν) (old w : ν → ℕ)
    (quorum : 2 * stake w cur ≤ 3 * stake w Q) :
    3 * stake old ((reference ∩ cur) \ Q) ≤
      stake old reference + 2 * (∑ k ∈ (reference ∩ cur) \ Q, (old k - w k)) +
        (∑ k ∈ Q ∩ cur, (w k - supported reference old k)) + 3 * stake w (Q \ cur) := by
  -- The quorum splits into its part inside `cur` and its part outside.
  have split (s t : Finset ν) : stake w s = stake w (s ∩ t) + stake w (s \ t) := by
    unfold stake
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s) (s₂ := t)),
      Finset.sdiff_inter_self_left, Nat.add_comm]
  have splitQ := split Q cur
  have splitCur := split cur Q
  have comm : stake w (cur ∩ Q) = stake w (Q ∩ cur) := by rw [Finset.inter_comm]
  -- A non-voter weighs at `x` at most its weight now and its fall.
  have nonvoters : stake old ((reference ∩ cur) \ Q) ≤
      stake w (cur \ Q) + ∑ k ∈ (reference ∩ cur) \ Q, (old k - w k) := by
    have sub : (reference ∩ cur) \ Q ⊆ cur \ Q :=
      Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _)
    have mono : stake w ((reference ∩ cur) \ Q) ≤ stake w (cur \ Q) := stake_mono sub
    have each : stake old ((reference ∩ cur) \ Q) ≤
        stake w ((reference ∩ cur) \ Q) + ∑ k ∈ (reference ∩ cur) \ Q, (old k - w k) := by
      unfold stake
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by omega
    omega
  -- A voter in `cur` weighs now at most its reference weight at `x` and its gain.
  have voters : stake w (Q ∩ cur) ≤
      stake old (reference ∩ Q) + ∑ k ∈ Q ∩ cur, (w k - supported reference old k) := by
    have each : stake w (Q ∩ cur) ≤ (∑ k ∈ Q ∩ cur, supported reference old k) +
        ∑ k ∈ Q ∩ cur, (w k - supported reference old k) := by
      unfold stake
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by omega
    have inside : (∑ k ∈ Q ∩ cur, supported reference old k) ≤ stake old (reference ∩ Q) := by
      have restrict : (∑ k ∈ Q ∩ cur, supported reference old k) =
          ∑ k ∈ (Q ∩ cur) ∩ reference, old k := by
        rw [← Finset.filter_mem_eq_inter (s := Q ∩ cur) (t := reference), Finset.sum_filter]
        rfl
      rw [restrict]
      exact stake_mono (fun k member => by
        simp only [Finset.mem_inter] at member ⊢
        exact ⟨member.2, member.1.1⟩)
    omega
  -- The voters and the non-voters among the reference keys are disjoint.
  have disjoint : stake old (reference ∩ Q) + stake old ((reference ∩ cur) \ Q) ≤
      stake old reference := by
    have union : stake old ((reference ∩ Q) ∪ ((reference ∩ cur) \ Q)) =
        stake old (reference ∩ Q) + stake old ((reference ∩ cur) \ Q) := by
      unfold stake
      refine Finset.sum_union (Finset.disjoint_left.mpr fun k one two => ?_)
      exact (Finset.mem_sdiff.mp two).2 (Finset.mem_inter.mp one).2
    rw [← union]
    exact stake_mono (Finset.union_subset Finset.inter_subset_left
      (Finset.sdiff_subset.trans Finset.inter_subset_left))
  omega

/-- With reference weights zero outside the reference, the change term is a gain and a loss.

It counts once the gain of the set over the reference weights.

It counts twice the loss of the reference against the weights of the set. -/
theorem stake_add_weightChange_supported [DecidableEq ν] (V₀ V : Finset ν) (w₀ w : ν → ℕ) :
    stake (supported V₀ w₀) (V \ V₀) + 2 * stake (supported V₀ w₀) (V₀ \ V) +
        weightChange (supported V₀ w₀) w V =
      (∑ v ∈ V, (w v - supported V₀ w₀ v)) + 2 * ∑ v ∈ V₀, (w₀ v - supported V w v) := by
  have over (S : Finset ν) (f : ν → ℕ) (inside : S ⊆ V₀ ∪ V) :
      ∑ v ∈ S, f v = ∑ v ∈ V₀ ∪ V, supported S f v :=
    (sum_supported S (V₀ ∪ V) f inside).symm
  have left : V \ V₀ ⊆ V₀ ∪ V := fun v h => Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
  have right : V₀ \ V ⊆ V₀ ∪ V := fun v h => Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
  unfold weightChange stake
  rw [over _ _ left, over _ _ right, over V _ Finset.subset_union_right,
    over V (fun v => supported V₀ w₀ v - w v) Finset.subset_union_right,
    over V₀ _ Finset.subset_union_left]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases a : v ∈ V₀ <;> by_cases b : v ∈ V <;> simp [supported, a, b]

/-- The Byzantine validators of `V` hold at most the fraction `num / den` of its stake.

The bound is not strict, as in Assumption 2 of the fast confirmation paper.

That assumption is in §3.2 of [arXiv 2405.00549v4](https://arxiv.org/abs/2405.00549v4).

It says nothing when the fraction is at least one, or when `V` has no stake. -/
def ByzantineStakeAtMost (w : ν → ℕ) (V : Finset ν) (J : Set ν) [DecidablePred (· ∈ J)]
    (num den : ℕ) : Prop :=
  -- The denominator is positive.
  --
  -- The validators outside `J` are the Byzantine ones.
  0 < den ∧ den * stake w {v ∈ V | v ∉ J} ≤ num * stake w V

namespace ByzantineStakeAtMost

variable {V : Finset ν} {J : Set ν} [DecidablePred (· ∈ J)] {num den : ℕ}

/-- The honest validators of `V` then hold at least the fraction `1 - num / den` of its stake. -/
theorem honest (bound : ByzantineStakeAtMost w V J num den) :
    (den - num) * stake w V ≤ den * stake w {v ∈ V | v ∈ J} := by
  have split : stake w {v ∈ V | v ∈ J} + stake w {v ∈ V | v ∉ J} = stake w V :=
    Finset.sum_filter_add_sum_filter_not V (· ∈ J) w
  have bound := bound.2
  have scaled :
      den * stake w V = den * stake w {v ∈ V | v ∈ J} + den * stake w {v ∈ V | v ∉ J} := by
    rw [← split, Nat.mul_add]
  rw [Nat.sub_mul]
  omega

/-- The bound holds for every fraction when every validator of `V` is honest. -/
theorem of_subset (num : ℕ) (positive : 0 < den) (all : ↑V ⊆ J) :
    ByzantineStakeAtMost w V J num den := by
  have : ({v ∈ V | v ∉ J} : Finset ν) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun v member => not_not.mpr (all member)
  simp [ByzantineStakeAtMost, this, stake, positive]

/-- The bound fails below one when every validator is Byzantine and `V` has stake. -/
theorem not_of_empty (below : num < den) (positive : 0 < stake w V) :
    ¬ByzantineStakeAtMost w V ∅ num den := by
  intro bound
  simp only [ByzantineStakeAtMost, Set.mem_empty_iff_false, not_false_eq_true,
    Finset.filter_true] at bound
  have := bound.2
  have := Nat.mul_lt_mul_of_pos_right below positive
  omega

end ByzantineStakeAtMost

end EthLib.Consensus.Models
