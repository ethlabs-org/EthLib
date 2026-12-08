module

public import EthLib.Consensus.Transition.EpochUpdates
public import EthLib.Consensus.Transition.PqDeposits
public import EthLib.Consensus.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.Block
import Std.Data.TreeSet.Lemmas
import EthLib.Base.Proofs.FilterM
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Proofs: the attester records

From PQ the state keeps an attester record for each validator that holds a seat in the attesting
set, hands one over, or handed one over in the previous epoch. A record whose attester exit epoch
is `FAR_FUTURE_EPOCH` holds a seat.

The records are counted through the writes the specification makes to them: the prune at the start
of the registry updates, a move to a free seat, and a replacement, which hands the seat of an
attesting record over at the entrant's booking. With bookings below `FAR_FUTURE_EPOCH` there are at
most `3 * MAX_ACTIVE_VALIDATORS` records and at most `MAX_ACTIVE_VALIDATORS` seat holders.

The counting reads the records as a list, with each validator's exit epoch as a number.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

namespace AttesterRecords

/-- A record that holds a seat. -/
def seat (r : AttesterRecord) : Prop := r.attesterExitEpoch = FAR_FUTURE_EPOCH

/-- A record that attests at `e`, by its window and its validator's exit. -/
def att (vx : ValidatorIndex → Nat) (e : Nat) (r : AttesterRecord) : Prop :=
  r.attesterActivationEpoch.toNat ≤ e ∧ e < r.attesterExitEpoch.toNat ∧ e < vx r.validatorIndex

/-- A seat record whose validator is still in place after `c`. -/
def holder (vx : ValidatorIndex → Nat) (c : Nat) (r : AttesterRecord) : Prop :=
  seat r ∧ c < vx r.validatorIndex

/-- A seat record whose validator exits at `c`. -/
def lag (vx : ValidatorIndex → Nat) (c : Nat) (r : AttesterRecord) : Prop :=
  seat r ∧ vx r.validatorIndex = c

/-- A record handed over in the epoch processing at `c`. -/
def newHand (c : Nat) (r : AttesterRecord) : Prop :=
  ¬ seat r ∧ r.attesterActivationEpoch.toNat = c

/-- A seat record in place after `c` that already attests at `c`: one that can be displaced. -/
def early (vx : ValidatorIndex → Nat) (c : Nat) (r : AttesterRecord) : Prop :=
  seat r ∧ c < vx r.validatorIndex ∧ r.attesterActivationEpoch.toNat ≤ c

/-- The count of the records that meet a property. -/
def count (p : AttesterRecord → Prop) [DecidablePred p] (rs : List AttesterRecord) : Nat :=
  rs.countP (fun r => decide (p r))

instance {r : AttesterRecord} : Decidable (seat r) := by unfold seat; infer_instance
instance {vx e r} : Decidable (att vx e r) := by unfold att; infer_instance
instance {vx c r} : Decidable (holder vx c r) := by unfold holder; infer_instance
instance {vx c r} : Decidable (lag vx c r) := by unfold lag; infer_instance
instance {c r} : Decidable (newHand c r) := by unfold newHand; infer_instance
instance {vx c r} : Decidable (early vx c r) := by unfold early; infer_instance

/-- The counting invariant after the epoch processing at `c`, under a queue end `Q`. -/
structure Bound3 (M c : Nat) (Q : Epoch) (vx : ValidatorIndex → Nat)
    (rs : List AttesterRecord) : Prop where
  weigh : ∀ e, c ≤ e + 1 → count (att vx e) rs ≤ M
  holders : count (holder vx c) rs ≤ M
  pair : count (lag vx c) rs + count (newHand c) rs + count (early vx c) rs ≤ M
  handover : ∀ r ∈ rs, ¬ seat r →
    c ≤ r.attesterExitEpoch.toNat ∧ r.attesterActivationEpoch.toNat ≤ c ∧ r.attesterExitEpoch ≤ Q
  kept : ∀ r ∈ rs, c ≤ vx r.validatorIndex

section counting
variable {α : Type} {p q s : α → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred s]

/-- Two disjoint properties that each imply a third count at most as many as the third. -/
theorem countP_add_le_of_disjoint (l : List α) (apart : ∀ x, p x → ¬ q x)
    (into : ∀ x, p x ∨ q x → s x) :
    l.countP (fun x => decide (p x)) + l.countP (fun x => decide (q x)) ≤
      l.countP (fun x => decide (s x)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases hp : p x
    · have := apart x hp; have := into x (.inl hp); simp_all; omega
    · by_cases hq : q x
      · have := into x (.inr hq); simp_all; omega
      · simp only [hp, hq, ite_false]; split <;> omega

/-- A list covered by four properties is no longer than their counts together. -/
theorem length_le_four (l : List α) {a b d f : α → Prop} [DecidablePred a] [DecidablePred b]
    [DecidablePred d] [DecidablePred f] (cover : ∀ x ∈ l, a x ∨ b x ∨ d x ∨ f x) :
    l.length ≤ l.countP (fun x => decide (a x)) + l.countP (fun x => decide (b x)) +
      l.countP (fun x => decide (d x)) + l.countP (fun x => decide (f x)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have rest := ih fun y member => cover y (List.mem_cons_of_mem _ member)
    have here := cover x List.mem_cons_self
    simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
    rcases here with h | h | h | h <;> simp only [h, ite_true] <;> split_ifs <;> omega

end counting

theorem countP_mono {l : List AttesterRecord} {p q : AttesterRecord → Prop}
    [DecidablePred p] [DecidablePred q] (le : ∀ x ∈ l, p x → q x) :
    count p l ≤ count q l :=
  List.countP_mono_left fun x member hp => by simp_all

/-- After the epoch processing at `c`, there are at most `3 * M` records. -/
theorem Bound3.total_le {M c : Nat} {Q : Epoch} {vx : ValidatorIndex → Nat}
    {rs : List AttesterRecord} (holds : Bound3 M c Q vx rs) : rs.length ≤ 3 * M := by
  -- Handed-over records from before `c` attest at `c - 1`.
  let old (r : AttesterRecord) : Prop := ¬ seat r ∧ r.attesterActivationEpoch.toNat < c
  have cover : ∀ r ∈ rs, old r ∨ newHand c r ∨ holder vx c r ∨ lag vx c r := by
    intro r member
    by_cases s : seat r
    · have := holds.kept r member
      rcases Nat.lt_or_eq_of_le this with lt | eq
      · exact .inr (.inr (.inl ⟨s, lt⟩))
      · exact .inr (.inr (.inr ⟨s, eq.symm⟩))
    · have := (holds.handover r member s).2.1
      rcases Nat.lt_or_eq_of_le this with lt | eq
      · exact .inl ⟨s, lt⟩
      · exact .inr (.inl ⟨s, eq⟩)
  have total := length_le_four rs cover
  have oldLe : count old rs ≤ M := by
    rcases Nat.eq_zero_or_pos c with zero | pos
    · have : count old rs = 0 := List.countP_eq_zero.mpr fun r _ h => by
        simp only [decide_eq_true_eq, old, zero, Nat.not_lt_zero, and_false] at h
      omega
    · refine Nat.le_trans (countP_mono fun r member h => ?_) (holds.weigh (c - 1) (by omega))
      obtain ⟨s, lt⟩ := h
      obtain ⟨exitLe, -, -⟩ := holds.handover r member s
      exact ⟨by omega, by omega, by have := holds.kept r member; omega⟩
  have := holds.holders
  have := holds.pair
  unfold count at *
  omega

theorem count_sublist {l k : List AttesterRecord} {p : AttesterRecord → Prop} [DecidablePred p]
    (sub : k.Sublist l) : count p k ≤ count p l := sub.countP_le

/-- The prune of the epoch processing at `c + 1` keeps a sublist whose records attest after `c`
and whose validators exit after `c`. -/
theorem Bound3.prune {M c : Nat} {Q : Epoch} {vx : ValidatorIndex → Nat}
    {rs kept : List AttesterRecord} (holds : Bound3 M c Q vx rs) (sub : kept.Sublist rs)
    (attests : ∀ r ∈ kept, c < r.attesterExitEpoch.toNat)
    (stays : ∀ r ∈ kept, c < vx r.validatorIndex) : Bound3 M (c + 1) Q vx kept := by
  refine ⟨fun e le => Nat.le_trans (count_sublist sub) (holds.weigh e (by omega)),
    Nat.le_trans (count_sublist sub) (Nat.le_trans
      (countP_mono fun r _ h => ⟨h.1, by have := h.2; omega⟩) holds.holders),
    ?_, fun r member s => ?_, fun r member => stays r member⟩
  · -- Nothing is handed over yet at `c + 1`; a lagging or early record held its seat after `c`.
    have none : count (newHand (c + 1)) kept = 0 := List.countP_eq_zero.mpr fun r member h => by
      simp only [decide_eq_true_eq, newHand] at h
      have := (holds.handover r (sub.subset member) h.1).2.1
      omega
    have both := countP_add_le_of_disjoint (p := lag vx (c + 1)) (q := early vx (c + 1))
      (s := holder vx c) kept (fun r h h' => by have := h.2; have := h'.2.1; omega)
      (fun r h => by rcases h with h | h <;> exact ⟨h.1, by first | omega | (have := h.2; omega)⟩)
    have := Nat.le_trans (count_sublist (p := holder vx c) sub) holds.holders
    unfold count at *
    omega
  · obtain ⟨-, act, exitLe⟩ := holds.handover r (sub.subset member) s
    exact ⟨by have := attests r member; omega, by omega, exitLe⟩

/-- A booking that writes no record. -/
theorem Bound3.raise {M c : Nat} {Q Q' : Epoch} {vx : ValidatorIndex → Nat}
    {rs : List AttesterRecord} (holds : Bound3 M c Q vx rs) (le : Q ≤ Q') : Bound3 M c Q' vx rs :=
  ⟨holds.weigh, holds.holders, holds.pair, fun r member s =>
    let ⟨a, b, d⟩ := holds.handover r member s; ⟨a, b, UInt64.le_trans d le⟩, holds.kept⟩

/-- Exits set after `c` lower the exit epoch of a record's validator from `FAR_FUTURE_EPOCH`
only. Validators with no record may exit at any epoch. -/
theorem Bound3.exits {M c : Nat} {Q : Epoch} {vx vx' : ValidatorIndex → Nat}
    {rs : List AttesterRecord} (holds : Bound3 M c Q vx rs)
    (set : ∀ r ∈ rs, vx' r.validatorIndex = vx r.validatorIndex ∨
      (vx r.validatorIndex = FAR_FUTURE_EPOCH.toNat ∧ c < vx' r.validatorIndex ∧
        vx' r.validatorIndex ≤ vx r.validatorIndex))
    (below : c < FAR_FUTURE_EPOCH.toNat) : Bound3 M c Q vx' rs := by
  have le (r) (m : r ∈ rs) : vx' r.validatorIndex ≤ vx r.validatorIndex := by
    rcases set r m with h | h <;> omega
  have after (r) (m : r ∈ rs) : c < vx' r.validatorIndex ↔ c < vx r.validatorIndex := by
    rcases set r m with h | h <;> omega
  have at_ (r) (m : r ∈ rs) : vx' r.validatorIndex = c ↔ vx r.validatorIndex = c := by
    rcases set r m with h | h <;> omega
  refine ⟨fun e le' => Nat.le_trans (countP_mono fun r m h =>
      ⟨h.1, h.2.1, Nat.lt_of_lt_of_le h.2.2 (le r m)⟩) (holds.weigh e le'), ?_, ?_,
    holds.handover, fun r member => ?_⟩
  · exact Nat.le_trans (countP_mono fun r m h => ⟨h.1, (after r m).mp h.2⟩) holds.holders
  · have a : count (lag vx' c) rs ≤ count (lag vx c) rs :=
      countP_mono fun r m h => ⟨h.1, (at_ r m).mp h.2⟩
    have b : count (early vx' c) rs ≤ count (early vx c) rs :=
      countP_mono fun r m h => ⟨h.1, (after r m).mp h.2.1, h.2.2⟩
    have := holds.pair
    omega
  · have := holds.kept r member
    rcases set r member with h | h <;> omega

/-- A move to a free seat at `c`, for a validator in place after `c`, books `b` after `c`. -/
theorem Bound3.move {M c : Nat} {Q b : Epoch} {vx : ValidatorIndex → Nat}
    {rs : List AttesterRecord} {i : ValidatorIndex} (holds : Bound3 M c Q vx rs)
    (free : count (holder vx c) rs < M) (booked : Q ≤ b) (after : c < b.toNat)
    (stays : c < vx i) : Bound3 M c b vx (rs ++ [⟨i, b, FAR_FUTURE_EPOCH⟩]) := by
  have newSeat : seat (⟨i, b, FAR_FUTURE_EPOCH⟩ : AttesterRecord) := rfl
  have one {p : AttesterRecord → Prop} [DecidablePred p] :
      count p [(⟨i, b, FAR_FUTURE_EPOCH⟩ : AttesterRecord)] ≤ 1 := List.countP_le_length
  refine ⟨fun e le => ?_, ?_, ?_, fun r member s => ?_, fun r member => ?_⟩
  · unfold count; rw [List.countP_append]
    by_cases late : b.toNat ≤ e
    · -- Each record attesting at `e` holds a seat after `c`: the handed-over ones have exited.
      have old : count (att vx e) rs ≤ count (holder vx c) rs := countP_mono fun r member h => by
        refine ⟨Classical.byContradiction fun s => ?_, by have := h.2.2; omega⟩
        have := (holds.handover r member s).2.2
        have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans this booked)
        have := h.2.1; omega
      have := @one (att vx e) _
      unfold count at *; omega
    · have zero : count (att vx e) [(⟨i, b, FAR_FUTURE_EPOCH⟩ : AttesterRecord)] = 0 := by
        simp [count, att]; omega
      have := holds.weigh e le
      unfold count at *; omega
  · unfold count; rw [List.countP_append]
    have := @one (holder vx c) _
    unfold count at *; omega
  · have l : count (lag vx c) [(⟨i, b, FAR_FUTURE_EPOCH⟩ : AttesterRecord)] = 0 := by
      simp [count, lag]; omega
    have n : count (newHand c) [(⟨i, b, FAR_FUTURE_EPOCH⟩ : AttesterRecord)] = 0 := by
      simp [count, newHand, seat]
    have d : count (early vx c) [(⟨i, b, FAR_FUTURE_EPOCH⟩ : AttesterRecord)] = 0 := by
      simp [count, early]; intro; omega
    have := holds.pair
    unfold count at *
    simp only [List.countP_append]
    omega
  · rcases List.mem_append.mp member with inside | fresh
    · obtain ⟨a, d, e⟩ := holds.handover r inside s
      exact ⟨a, d, UInt64.le_trans e booked⟩
    · simp only [List.mem_singleton] at fresh; subst fresh; exact absurd newSeat s
  · rcases List.mem_append.mp member with inside | fresh
    · exact holds.kept r inside
    · simp only [List.mem_singleton] at fresh; subst fresh; exact Nat.le_of_lt stays

/-- The count after a record is rewritten in place and one is appended. -/
theorem count_set_append {rs : List AttesterRecord} {k : Nat} (hk : k < rs.length)
    {y z : AttesterRecord} {p : AttesterRecord → Prop} [DecidablePred p] :
    count p (rs.set k y ++ [z]) + (if p rs[k] then 1 else 0) =
      count p rs + (if p y then 1 else 0) + (if p z then 1 else 0) := by
  unfold count
  rw [List.countP_append, List.countP_set hk]
  have pos : (if p rs[k] then 1 else 0) ≤ rs.countP (fun r => decide (p r)) := by
    split
    · exact List.countP_pos_iff.mpr ⟨_, List.getElem_mem hk, by simpa⟩
    · exact Nat.zero_le _
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at *
  split <;> split <;> split <;> simp_all

/-- A replacement at `c` hands the seat of the attesting record `k`, whose validator is not
exiting, over at the entrant's booking `b`, after `c` and below `FAR_FUTURE_EPOCH`. -/
theorem Bound3.displace {M c : Nat} {Q b : Epoch} {vx : ValidatorIndex → Nat}
    {rs : List AttesterRecord} {i : ValidatorIndex} {k : Nat} (holds : Bound3 M c Q vx rs)
    (hk : k < rs.length) (seated : seat rs[k]) (attesting : rs[k].attesterActivationEpoch.toNat ≤ c)
    (notExiting : vx rs[k].validatorIndex = FAR_FUTURE_EPOCH.toNat)
    (below : c < FAR_FUTURE_EPOCH.toNat) (after : c < b.toNat) (booked : Q ≤ b)
    (notFar : b ≠ FAR_FUTURE_EPOCH) (stays : c < vx i) :
    Bound3 M c b vx (rs.set k { rs[k] with attesterExitEpoch := b } ++
      [⟨i, b, FAR_FUTURE_EPOCH⟩]) := by
  have ySeat : ¬ seat { rs[k] with attesterExitEpoch := b } := notFar
  have zSeat : seat (⟨i, b, FAR_FUTURE_EPOCH⟩ : AttesterRecord) := rfl
  have bFar : b.toNat < FAR_FUTURE_EPOCH.toNat := by
    have := b.toNat_lt
    have : b.toNat ≠ FAR_FUTURE_EPOCH.toNat := fun same => notFar (UInt64.toNat_inj.mp same)
    change b.toNat < 2 ^ 64 - 1
    change b.toNat ≠ 2 ^ 64 - 1 at this
    omega
  have xExit : rs[k].attesterExitEpoch.toNat = FAR_FUTURE_EPOCH.toNat := by
    unfold seat at seated; rw [seated]
  refine ⟨fun e le => ?_, ?_, ?_, fun r member s => ?_, fun r member => ?_⟩
  · have eq := count_set_append hk (y := { rs[k] with attesterExitEpoch := b })
      (z := ⟨i, b, FAR_FUTURE_EPOCH⟩) (p := att vx e)
    have := holds.weigh e le
    simp only [att] at eq
    split_ifs at eq <;> simp_all <;> omega
  · have eq := count_set_append hk (y := { rs[k] with attesterExitEpoch := b })
      (z := ⟨i, b, FAR_FUTURE_EPOCH⟩) (p := holder vx c)
    have := holds.holders
    simp only [holder] at eq
    split_ifs at eq <;> simp_all
  · have l := count_set_append hk (y := { rs[k] with attesterExitEpoch := b })
      (z := ⟨i, b, FAR_FUTURE_EPOCH⟩) (p := lag vx c)
    have n := count_set_append hk (y := { rs[k] with attesterExitEpoch := b })
      (z := ⟨i, b, FAR_FUTURE_EPOCH⟩) (p := newHand c)
    have d := count_set_append hk (y := { rs[k] with attesterExitEpoch := b })
      (z := ⟨i, b, FAR_FUTURE_EPOCH⟩) (p := early vx c)
    have := holds.pair
    simp only [lag, newHand, early] at l n d
    split_ifs at l n d <;> simp_all <;> omega
  · rcases List.mem_append.mp member with inside | fresh
    · rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · obtain ⟨a, d, e⟩ := holds.handover r old s
        exact ⟨a, d, UInt64.le_trans e booked⟩
      · exact ⟨show c ≤ b.toNat by omega, attesting, UInt64.le_refl _⟩
    · simp only [List.mem_singleton] at fresh; subst fresh; exact absurd zSeat s
  · rcases List.mem_append.mp member with inside | fresh
    · rcases List.mem_or_eq_of_mem_set inside with old | rfl
      · exact holds.kept r old
      · exact holds.kept rs[k] (List.getElem_mem hk)
    · simp only [List.mem_singleton] at fresh; subst fresh; exact Nat.le_of_lt stays

/-- At the upgrade every record holds a seat and there are at most `M`. -/
theorem Bound3.of_seats {M c : Nat} {Q : Epoch} {vx : ValidatorIndex → Nat}
    {rs : List AttesterRecord} (all : ∀ r ∈ rs, seat r) (few : rs.length ≤ M)
    (stay : ∀ r ∈ rs, c ≤ vx r.validatorIndex) : Bound3 M c Q vx rs := by
  have le {p : AttesterRecord → Prop} [DecidablePred p] : count p rs ≤ M :=
    Nat.le_trans List.countP_le_length few
  have none : count (newHand c) rs = 0 :=
    List.countP_eq_zero.mpr fun r member h => by simp_all [newHand]
  have both := countP_add_le_of_disjoint (p := lag vx c) (q := early vx c) (s := fun _ => True) rs
    (fun r h h' => by have := h.2; have := h'.2.1; omega) (fun _ _ => trivial)
  refine ⟨fun _ _ => le, le, ?_, fun r member s => absurd (all r member) s, stay⟩
  rw [none, Nat.add_zero]
  exact Nat.le_trans both (le (p := fun _ => True))

def Unique (rs : List AttesterRecord) : Prop := (rs.map (·.validatorIndex)).Nodup

theorem Unique.sublist {rs kept : List AttesterRecord} (holds : Unique rs)
    (sub : kept.Sublist rs) : Unique kept :=
  (sub.map _).nodup holds

/-- Appending a record of a validator with no record keeps one record per validator. -/
theorem Unique.push {rs : List AttesterRecord} (holds : Unique rs) {r : AttesterRecord}
    (fresh : r.validatorIndex ∉ rs.map (·.validatorIndex)) : Unique (rs ++ [r]) := by
  unfold Unique
  rw [List.map_append, List.nodup_append]
  refine ⟨holds, by simp, ?_⟩
  intro a member b other
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at other
  subst other
  exact fun same => fresh (same ▸ member)

/-- Rewriting a record in place, for the same validator, keeps one record per validator. -/
theorem Unique.set {rs : List AttesterRecord} (holds : Unique rs) {k : Nat} (hk : k < rs.length)
    {r : AttesterRecord} (same : r.validatorIndex = rs[k].validatorIndex) :
    Unique (rs.set k r) := by
  unfold Unique
  rw [List.map_set, same]
  have : (rs.map (·.validatorIndex)).set k (rs[k].validatorIndex) = rs.map (·.validatorIndex) := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    rw [List.getElem_set]
    split <;> simp_all
  rw [this]
  exact holds

end AttesterRecords

/-! ## The writes of the specification on a state -/

section
variable {preset : Preset} {fork : Base.Fork}

open AttesterRecords

/-- The records of a PQ state, as a list in record order. -/
def records (s : BeaconState preset fork) (pq : .pq ≤ fork) : List AttesterRecord :=
  (s.attesterRecords pq).data.toList

/-- Setting a validator keeps the records, the end of the consolidation queue and the slot. -/
private theorem setValidator_keeps {s t : BeaconState preset fork} {index : ValidatorIndex}
    {v : Validator} (set : s.setValidator index v = .ok t) :
    t.attesterRecords = s.attesterRecords ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧ t.slot = s.slot := by
  unfold BeaconState.setValidator at set
  split at set
  · cases set; exact ⟨rfl, rfl, rfl⟩
  · cases set

/-- PQ `move_to_attesting_set` appends a seat record at its booking `b`, the new end of the
consolidation queue. The booking is no earlier than the old end, and after the current epoch. -/
theorem moveToAttestingSet_records {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {balance : Gwei} {b : Epoch}
    (moved : moveToAttestingSet config s pq index balance = .ok (t, b)) :
    records t pq = records s pq ++ [⟨index, b, FAR_FUTURE_EPOCH⟩] ∧
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) = b ∧
      s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤ b ∧
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ b.toNat ∧
      t.slot = s.slot := by
  unfold moveToAttestingSet at moved
  obtain ⟨⟨booked, epoch⟩, churned, rest⟩ := bind_ok_iff.mp moved
  obtain ⟨earliest, -, -⟩ := computeConsolidationEpochAndUpdateChurn_earliest churned
  obtain ⟨first, queued⟩ := computeConsolidationEpochAndUpdateChurn_first churned
  have bookedSlot : booked.slot = s.slot := by
    obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churned
    rfl
  have bookedRecords : booked.attesterRecords = s.attesterRecords := by
    obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps churned
    rfl
  obtain ⟨v, -, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · obtain ⟨u, set, rest⟩ := bind_ok_iff.mp rest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    obtain ⟨keptRecords, keptEarliest, keptSlot⟩ := setValidator_keeps set
    refine ⟨?_, by rw [keptEarliest]; exact earliest, queued, first, keptSlot.trans bookedSlot⟩
    simp [records, keptRecords, bookedRecords]
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨by simp [records, bookedRecords], earliest, queued, first, bookedSlot⟩

/-- PQ `prune_attester_records` keeps a sublist of the records, each attesting after the previous
epoch, of a validator of the registry that exits after it. It keeps the end of the consolidation
queue, the slot and the registry. -/
theorem pruneAttesterRecords_records {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (pruned : pruneAttesterRecords s pq = .ok t) :
    (records t pq).Sublist (records s pq) ∧
      (∀ r ∈ records t pq, getPreviousEpoch s < r.attesterExitEpoch ∧
        ∃ v, s.validators.data[r.validatorIndex.toNat]? = some v ∧
          getPreviousEpoch s < v.exitEpoch) ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧ t.slot = s.slot ∧
      t.validators = s.validators := by
  unfold pruneAttesterRecords at pruned
  obtain ⟨kept, filtered, rest⟩ := bind_ok_iff.mp pruned
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  have listed := Array.toList_filterM (xs := (s.attesterRecords pq).data)
    (p := fun record : AttesterRecord =>
      (if record.attesterExitEpoch ≤ getPreviousEpoch s then pure false else do
        let validator ← getValidator s record.validatorIndex
        pure (decide (getPreviousEpoch s < validator.exitEpoch)) : Except AccessorError Bool))
  have ok := listed.symm
  simp only [filtered] at ok
  refine ⟨sublist_of_filterM_ok ok, fun r member => ?_, rfl, rfl, rfl⟩
  have passes := passes_of_mem_filterM_ok ok member
  split at passes
  · simp [pure, Except.pure] at passes
  · rename_i late
    obtain ⟨v, found, passes⟩ := bind_ok_iff.mp passes
    simp only [pure, Except.pure, Except.ok.injEq, decide_eq_true_eq] at passes
    exact ⟨UInt64.not_le.mp late, v, getValidator_eq_ok_iff.mp found, passes⟩

/-- PQ `replace_attesting_validator`, for an entrant with no record and a replaced validator
with one: the entrant's seat record is appended at its booking `b`, and the first record of the
replaced validator, at position `k`, hands its seat over at `b`. -/
theorem replaceAttestingValidator_records {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (fresh : index ∉ (records s pq).map (·.validatorIndex))
    (held : replaced ∈ (records s pq).map (·.validatorIndex))
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    ∃ (b : Epoch) (k : Nat) (hk : k < (records s pq).length),
      (records s pq).findIdx? (·.validatorIndex == replaced) = some k ∧
      records t pq = (records s pq).set k { (records s pq)[k] with attesterExitEpoch := b } ++
        [⟨index, b, FAR_FUTURE_EPOCH⟩] ∧
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) = b ∧
      s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≤ b ∧
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ b.toNat ∧
      t.slot = s.slot := by
  unfold replaceAttestingValidator at replace
  obtain ⟨⟨m, b⟩, moved, rest⟩ := bind_ok_iff.mp replace
  obtain ⟨appended, earliest, queued, first, slot⟩ := moveToAttestingSet_records moved
  -- The entrant's first record is the appended one, since it had none before.
  have noneBefore : (records s pq).find? (·.validatorIndex == index) = none :=
    List.find?_eq_none.mpr fun r member same => fresh
      (List.mem_map.mpr ⟨r, member, by simpa using same⟩)
  have entering : getAttesterRecord? m pq index = some ⟨index, b, FAR_FUTURE_EPOCH⟩ := by
    unfold getAttesterRecord?
    rw [← Array.find?_toList]
    change (records m pq).find? _ = _
    rw [appended, List.find?_append, noneBefore]
    simp
  -- The replaced validator's first record is before the appended one.
  obtain ⟨k, found⟩ : ∃ k, (records s pq).findIdx? (·.validatorIndex == replaced) = some k := by
    obtain ⟨r, member, same⟩ := List.mem_map.mp held
    have some : ((records s pq).findIdx? (·.validatorIndex == replaced)).isSome := by
      rw [List.findIdx?_isSome]
      exact List.any_eq_true.mpr ⟨r, member, by simp [same]⟩
    exact Option.isSome_iff_exists.mp some
  obtain ⟨hk, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have position : (m.attesterRecords pq).data.findIdx? (·.validatorIndex == replaced) = some k := by
    rcases hm : (m.attesterRecords pq).data with ⟨l⟩
    have : l = records s pq ++ [⟨index, b, FAR_FUTURE_EPOCH⟩] := by
      rw [← appended]; simp [records, hm]
    subst this
    simp [List.findIdx?_append, found]
  simp only [entering, position] at rest
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  refine ⟨b, k, hk, found, ?_, earliest, queued, first, slot⟩
  change (Array.modify (m.attesterRecords pq).data k _).toList = _
  rw [Array.toList_modify]
  change (records m pq).modify k _ = _
  rw [appended, List.modify_eq_set_get _ (by simp; omega), List.set_append]
  simp [hk, List.getElem_append_left hk]

/-! ## Well-formed records -/

/-- A validator's exit epoch as a number; `FAR_FUTURE_EPOCH` outside the registry. -/
def exitOf (s : BeaconState preset fork) (i : ValidatorIndex) : Nat :=
  ((s.validators.data[i.toNat]?.map (·.exitEpoch)).getD FAR_FUTURE_EPOCH).toNat

/-- At most `k * MAX_ACTIVE_VALIDATORS` attester records. -/
def RecordsBounded (k : Nat) (config : Config) (s : BeaconState preset fork) (pq : .pq ≤ fork) :
    Prop :=
  (records s pq).length ≤ k * config.MAX_ACTIVE_VALIDATORS.toNat

/-- Every attester record names a validator of the registry, and a validator whose activation
epoch is `FAR_FUTURE_EPOCH` has records only with attester activation `FAR_FUTURE_EPOCH` that hold
a seat: only an attesting holder, which is active, hands its seat over. -/
def RecordsFollowActivation (s : BeaconState preset fork) (pq : .pq ≤ fork) : Prop :=
  ∀ r ∈ records s pq, ∃ v, s.validators.data[r.validatorIndex.toNat]? = some v ∧
    (v.activationEpoch = FAR_FUTURE_EPOCH →
      r.attesterActivationEpoch = FAR_FUTURE_EPOCH ∧ r.attesterExitEpoch = FAR_FUTURE_EPOCH)

/-- The attester records of a PQ state, between steps, are well formed. -/
structure RecordsWellFormed (config : Config) (s : BeaconState preset fork) (pq : .pq ≤ fork) :
    Prop where
  unique : s.AttesterRecordsUnique
  inRegistry : ∀ r ∈ records s pq, r.validatorIndex.toNat < s.validators.data.size
  activated : ∀ r ∈ records s pq, ∃ v, s.validators.data[r.validatorIndex.toNat]? = some v ∧
    v.activationEpoch ≠ FAR_FUTURE_EPOCH
  -- The counting invariant, after the epoch processing at the previous epoch.
  counted : Bound3 config.MAX_ACTIVE_VALIDATORS.toNat ((getCurrentEpoch s).toNat - 1)
    (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) (exitOf s) (records s pq)

/-- Every record of a well-formed state has an activated validator. -/
theorem recordsActivated {config : Config} {s : BeaconState preset fork} {pq : .pq ≤ fork}
    (wf : RecordsWellFormed config s pq) {r : AttesterRecord} (member : r ∈ records s pq) :
    ∃ v, s.validators.data[r.validatorIndex.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH :=
  wf.activated r member

/-- The records of a well-formed state name each validator at most once. -/
theorem RecordsWellFormed.attesterRecordsUnique {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq) : s.AttesterRecordsUnique :=
  wf.unique

/-- A well-formed state has at most `3 * MAX_ACTIVE_VALIDATORS` records. -/
theorem RecordsWellFormed.bounded {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq) : RecordsBounded 3 config s pq :=
  wf.counted.total_le

/-- A well-formed state has at most `4 * MAX_ACTIVE_VALIDATORS` records. -/
theorem RecordsWellFormed.bounded_four {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq) : RecordsBounded 4 config s pq :=
  Nat.le_trans wf.bounded (Nat.mul_le_mul_right _ (by decide))

/-- With unique records, the first record of a validator that has one is its record. -/
theorem find?_of_unique {rs : List AttesterRecord} (unique : (rs.map (·.validatorIndex)).Nodup)
    {r : AttesterRecord} (member : r ∈ rs) :
    rs.find? (·.validatorIndex == r.validatorIndex) = some r := by
  obtain ⟨r', found⟩ : ∃ r', rs.find? (·.validatorIndex == r.validatorIndex) = some r' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨r, member, by simp⟩)
  have same : r'.validatorIndex = r.validatorIndex := by simpa using List.find?_some found
  rw [found, List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some found) member same]

/-- With unique records, the record that `getAttesterRecord?` reads for a validator with a record
is its record. -/
theorem getAttesterRecord?_of_unique {s : BeaconState preset fork} {pq : .pq ≤ fork}
    (unique : s.AttesterRecordsUnique) {r : AttesterRecord} (member : r ∈ records s pq) :
    getAttesterRecord? s pq r.validatorIndex = some r := by
  unfold getAttesterRecord?
  rw [← Array.find?_toList]
  exact find?_of_unique (unique pq) member

/-- A well-formed state has at most `MAX_ACTIVE_VALIDATORS` seat holders. -/
theorem RecordsWellFormed.seatHolders_le {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (wf : RecordsWellFormed config s pq) :
    (getSeatHolders s pq).length ≤ config.MAX_ACTIVE_VALIDATORS.toNat := by
  unfold getSeatHolders
  change ((records s pq).map (·.validatorIndex) |>.filter (hasSeat s pq)).length ≤ _
  rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  refine Nat.le_trans (List.countP_mono_left fun r member held => ?_) wf.counted.holders
  simp only [decide_eq_true_eq]
  simp only [Function.comp] at held
  unfold hasSeat at held
  rw [getAttesterRecord?_of_unique wf.unique member] at held
  split at held
  · rename_i record v recordEq found
    cases recordEq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at held
    refine ⟨held.1, ?_⟩
    have := UInt64.lt_iff_toNat_lt.mp held.2
    simp only [exitOf, found, Option.map_some, Option.getD_some]
    omega
  · simp at held

/-! ## Activation and the records, without a ceiling -/

/-- A step that keeps the registry's positions and leaves no activated validator unactivated. -/
def ActivationKept {fork' : Base.Fork} (s : BeaconState preset fork)
    (t : BeaconState preset fork') : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v → ∃ w,
    t.validators.data[i]? = some w ∧
      (w.activationEpoch = FAR_FUTURE_EPOCH → v.activationEpoch = FAR_FUTURE_EPOCH)

theorem ActivationKept.refl (s : BeaconState preset fork) : ActivationKept s s :=
  fun _ v found => ⟨v, found, id⟩

theorem ActivationKept.trans {f g h : Base.Fork} {s : BeaconState preset f}
    {m : BeaconState preset g} {t : BeaconState preset h} (one : ActivationKept s m)
    (two : ActivationKept m t) : ActivationKept s t := fun i v found => by
  obtain ⟨u, mid, back⟩ := one i v found
  obtain ⟨w, last, back'⟩ := two i u mid
  exact ⟨w, last, back ∘ back'⟩

theorem ActivationKept.of_data {f : Base.Fork} {s : BeaconState preset fork}
    {t : BeaconState preset f} (same : t.validators.data = s.validators.data) :
    ActivationKept s t := fun _ v found => ⟨v, by rw [same]; exact found, id⟩

/-- Records that keep or drop records, over a registry that keeps activations, follow them. -/
theorem RecordsFollowActivation.of_kept {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (held : RecordsFollowActivation s pq) (kept : ActivationKept s t)
    (sub : ∀ r ∈ records t pq, r ∈ records s pq) : RecordsFollowActivation t pq := by
  intro r member
  obtain ⟨v, found, far⟩ := held r (sub r member)
  obtain ⟨w, read, back⟩ := kept _ v found
  exact ⟨w, read, far ∘ back⟩

/-- PQ `move_to_attesting_set` writes only the activation epoch of the entrant, and only from
`FAR_FUTURE_EPOCH` to its booking. -/
theorem moveToAttestingSet_validators {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {balance : Gwei} {b : Epoch}
    (moved : moveToAttestingSet config s pq index balance = .ok (t, b)) :
    ∃ v, s.validators.data[index.toNat]? = some v ∧ ∀ i : Nat,
      t.validators.data[i]? = if i = index.toNat then
        some (if v.activationEpoch = FAR_FUTURE_EPOCH then { v with activationEpoch := b } else v)
      else s.validators.data[i]? := by
  unfold moveToAttestingSet at moved
  obtain ⟨⟨booked, epoch⟩, churned, rest⟩ := bind_ok_iff.mp moved
  obtain ⟨-, same, -⟩ := computeConsolidationEpochAndUpdateChurn_earliest churned
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  have read : s.validators.data[index.toNat]? = some v := by
    have := getValidator_eq_ok_iff.mp found
    simpa [same] using this
  refine ⟨v, read, fun i => ?_⟩
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  split at rest
  · rename_i far
    obtain ⟨u, set, rest⟩ := bind_ok_iff.mp rest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    obtain ⟨_, rfl⟩ := setValidator_ok set
    have far' : v.activationEpoch = FAR_FUTURE_EPOCH := by simpa using far
    by_cases at_ : i = index.toNat
    · subst at_
      simp [BeaconState.putValidator, far']
    · simp [BeaconState.putValidator, at_, same, Ne.symm at_]
  · rename_i far
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    have far' : ¬ v.activationEpoch = FAR_FUTURE_EPOCH := by simpa using far
    by_cases at_ : i = index.toNat
    · subst at_
      simp [far', same, read]
    · simp [at_, same]

/-- A move of a validator with no record keeps the records unique and following activation. -/
theorem moveToAttestingSet_follow {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {balance : Gwei} {b : Epoch}
    (unique : Unique (records s pq)) (held : RecordsFollowActivation s pq)
    (fresh : index ∉ (records s pq).map (·.validatorIndex))
    (moved : moveToAttestingSet config s pq index balance = .ok (t, b)) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept s t ∧
      t.validators.data.size = s.validators.data.size := by
  obtain ⟨appended, -⟩ := moveToAttestingSet_records moved
  obtain ⟨v, read, each⟩ := moveToAttestingSet_validators moved
  have kept : ActivationKept s t := by
    intro i u found
    rw [each i]
    split
    · rename_i at_
      subst at_
      obtain rfl := Option.some.inj (read.symm.trans found)
      refine ⟨_, rfl, fun far => ?_⟩
      split at far
      · assumption
      · exact far
    · exact ⟨u, found, id⟩
  have size : t.validators.data.size = s.validators.data.size := by
    apply Nat.le_antisymm
    · refine Nat.le_of_not_lt fun more => ?_
      have := each s.validators.data.size
      have none : s.validators.data[s.validators.data.size]? = none := by simp
      have inside := (Array.getElem?_eq_some_iff.mp read).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), none] at this
      simp [Array.getElem?_eq_getElem more] at this
    · refine Nat.le_of_not_lt fun less => ?_
      obtain ⟨w, found, -⟩ := kept (t.validators.data.size)
        s.validators.data[t.validators.data.size] (by simp [less])
      simp at found
  refine ⟨?_, fun r member => ?_, kept, size⟩
  · rw [appended]
    exact Unique.push unique fresh
  rw [appended, List.mem_append, List.mem_singleton] at member
  rcases member with old | rfl
  · obtain ⟨u, found, far⟩ := held r old
    obtain ⟨w, found', back⟩ := kept _ u found
    exact ⟨w, found', far ∘ back⟩
  · refine ⟨if v.activationEpoch = FAR_FUTURE_EPOCH then { v with activationEpoch := b } else v,
      by rw [each]; simp, fun far => ?_⟩
    dsimp only at far ⊢
    split at far
    · exact ⟨far, rfl⟩
    · exact absurd far ‹_›

/-- A replacement of an activated holder by a validator with no record keeps the records unique
and following activation. -/
theorem replaceAttestingValidator_follow {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (unique : Unique (records s pq)) (held : RecordsFollowActivation s pq)
    (fresh : index ∉ (records s pq).map (·.validatorIndex))
    (holds : replaced ∈ (records s pq).map (·.validatorIndex))
    (activated : ∃ v, s.validators.data[replaced.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept s t ∧
      t.validators.data.size = s.validators.data.size := by
  obtain ⟨b, k, hk, found, written, tEarliest, -⟩ :=
    replaceAttestingValidator_records fresh holds replace
  have replace' := replace
  unfold replaceAttestingValidator at replace'
  obtain ⟨⟨m, b'⟩, moved, rest⟩ := bind_ok_iff.mp replace'
  obtain ⟨mUnique, mHeld, kept, size⟩ := moveToAttestingSet_follow unique held fresh moved
  have shape : ∃ recs, t = { m with attesterRecords := recs } := by
    simp only at rest
    split at rest
    · split at rest
      · simp only [pure, Except.pure, Except.ok.injEq] at rest
        exact ⟨_, rest.symm⟩
      · cases rest
    · cases rest
  obtain ⟨recs, shape⟩ := shape
  have validators : t.validators = m.validators := by rw [shape]
  obtain ⟨_, atK, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have atK' : (records s pq)[k].validatorIndex = replaced := by simpa using atK
  have mapSame : ((records s pq).set k
      { (records s pq)[k] with attesterExitEpoch := b }).map (·.validatorIndex) =
      (records s pq).map (·.validatorIndex) := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.getElem_map, List.getElem_set]
    split <;> simp_all
  have kept' : ActivationKept s t := by
    intro i v found'
    obtain ⟨w, read, back⟩ := kept i v found'
    exact ⟨w, by rw [validators]; exact read, back⟩
  refine ⟨?_, fun r member => ?_, kept', by rw [validators]; exact size⟩
  · rw [written]
    apply Unique.push _ (by rw [mapSame]; exact fresh)
    unfold AttesterRecords.Unique
    rw [mapSame]
    exact unique
  · have mRecords := (moveToAttestingSet_records moved).1
    rw [written, List.mem_append] at member
    rcases member with old | new
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem old
      rw [List.getElem_set]
      split
      · rename_i same
        subst same
        obtain ⟨v, read, notFar⟩ := activated
        obtain ⟨w, read', back⟩ := kept' _ v read
        refine ⟨w, by simpa [atK'] using read', fun far => absurd (back far) notFar⟩
      · have inS : (records s pq)[j]'(by simpa using hj) ∈ records m pq := by
          rw [mRecords]; exact List.mem_append_left _ (List.getElem_mem _)
        obtain ⟨w, read, far⟩ := mHeld _ inS
        exact ⟨w, by rw [validators]; exact read, far⟩
    · have inM : r ∈ records m pq := by
        rw [mRecords]
        have bb : b' = b := by
          obtain ⟨-, e', -⟩ := moveToAttestingSet_records moved
          rw [← e', ← tEarliest, shape]
        subst bb
        exact List.mem_append_right _ new
      obtain ⟨w, read, far⟩ := mHeld _ inM
      exact ⟨w, by rw [validators]; exact read, far⟩

/-- The moves of the free seats, for distinct validators with no record, keep the records unique
and following activation, and append the movers' indices. -/
theorem moves_follow {config : Config} {pq : .pq ≤ fork} :
    ∀ (l : List ValidatorIndex) (w t : BeaconState preset fork), l.Nodup →
      (∀ n ∈ l, n ∉ (records w pq).map (·.validatorIndex)) →
      Unique (records w pq) → RecordsFollowActivation w pq →
      l.foldlM (init := w) (fun state index => do
          let seatBalance ← getSeatEffectiveBalance state index
          return (← moveToAttestingSet config state pq index seatBalance).1) = .ok t →
      Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept w t ∧
        t.validators.data.size = w.validators.data.size ∧
        (records t pq).map (·.validatorIndex) = (records w pq).map (·.validatorIndex) ++ l ∧
        t.slot = w.slot
  | [], w, t, _, _, unique, held, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨unique, held, .refl _, rfl, by simp, rfl⟩
  | n :: rest, w, t, nodup, fresh, unique, held, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, ok⟩ := ok
    obtain ⟨_, -, ⟨m', b⟩, movedOk, last⟩ := step
    simp only [pure, Except.pure, Except.ok.injEq] at last
    subst last
    obtain ⟨mUnique, mHeld, mKept, mSize⟩ :=
      moveToAttestingSet_follow unique held (fresh n (by simp)) movedOk
    have mIdx : (records m' pq).map (·.validatorIndex) =
        (records w pq).map (·.validatorIndex) ++ [n] := by
      rw [(moveToAttestingSet_records movedOk).1]; simp
    have nodup' := List.nodup_cons.mp nodup
    obtain ⟨tUnique, tHeld, tKept, tSize, tIdx, tSlot⟩ := moves_follow rest m' t nodup'.2
      (fun x member => by
        rw [mIdx, List.mem_append, List.mem_singleton]
        rintro (old | rfl)
        · exact fresh x (by simp [member]) old
        · exact nodup'.1 member) mUnique mHeld ok
    exact ⟨tUnique, tHeld, mKept.trans tKept, tSize.trans mSize, by rw [tIdx, mIdx]; simp,
      tSlot.trans (moveToAttestingSet_records movedOk).2.2.2.2⟩

/-- The replacements of the seat updates, each of an activated holder by a validator with no
record, keep the records unique and following activation. -/
theorem replaces_follow {config : Config} {pq : .pq ≤ fork} :
    ∀ (ps : List (ValidatorIndex × ValidatorIndex)) (w t : BeaconState preset fork),
      (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, p.1 ∉ (records w pq).map (·.validatorIndex)) →
      (∀ p ∈ ps, p.2 ∈ (records w pq).map (·.validatorIndex) ∧
        ∃ v, w.validators.data[p.2.toNat]? = some v ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH) →
      Unique (records w pq) → RecordsFollowActivation w pq →
      ps.foldlM (init := w) (fun state (index, replaced) => do
          let seatBalance ← getSeatEffectiveBalance state index
          replaceAttestingValidator config state pq replaced index seatBalance) = .ok t →
      Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept w t ∧
        t.validators.data.size = w.validators.data.size ∧ t.slot = w.slot
  | [], w, t, _, _, _, unique, held, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨unique, held, .refl _, rfl, rfl⟩
  | (n, d) :: rest, w, t, nodup, fresh, holders, unique, held, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, ok⟩ := ok
    obtain ⟨_, -, replace⟩ := step
    obtain ⟨dHeld, dActive⟩ := holders (n, d) (by simp)
    obtain ⟨mUnique, mHeld, mKept, mSize⟩ :=
      replaceAttestingValidator_follow unique held (fresh (n, d) (by simp)) dHeld dActive replace
    obtain ⟨b, k, hk, found, written, -, -, -, mSlot⟩ :=
      replaceAttestingValidator_records (fresh (n, d) (by simp)) dHeld replace
    have mIdx : (records m pq).map (·.validatorIndex) =
        (records w pq).map (·.validatorIndex) ++ [n] := by
      rw [written, List.map_append]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_map, List.getElem_set]
      split <;> simp_all
    have nodup' := List.nodup_cons.mp nodup
    have grows : ∀ x ∈ (records w pq).map (·.validatorIndex),
        x ∈ (records m pq).map (·.validatorIndex) := fun x member => by
      rw [mIdx]; exact List.mem_append_left _ member
    obtain ⟨tUnique, tHeld, tKept, tSize, tSlot⟩ := replaces_follow rest m t nodup'.2
      (fun p member => by
        rw [mIdx, List.mem_append, List.mem_singleton]
        rintro (old | same)
        · exact fresh p (by simp [member]) old
        · have inRest : p.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨p, member, rfl⟩
          rw [same] at inRest
          exact nodup'.1 inRest)
      (fun p member => by
        obtain ⟨inW, v, read, notFar⟩ := holders p (by simp [member])
        obtain ⟨u, read', back⟩ := mKept _ v read
        exact ⟨grows _ inW, u, read', fun far => notFar (back far)⟩)
      mUnique mHeld ok
    exact ⟨tUnique, tHeld, mKept.trans tKept, tSize.trans mSize, tSlot.trans mSlot⟩

/-- Each item that a successful `filterMapM` keeps is the image of an item of its list. -/
private theorem filterMapM_loop_mem {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ (as : List α) (bs out : List β), List.filterMapM.loop f as bs = .ok out →
      ∀ y ∈ out, y ∈ bs ∨ ∃ x ∈ as, f x = .ok (some y)
  | [], bs, out, ok => by
    simp only [List.filterMapM.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    intro y member
    exact .inl (List.mem_reverse.mp member)
  | a :: as, bs, out, ok => by
    simp only [List.filterMapM.loop, bind_ok_iff] at ok
    obtain ⟨o, fa, rest⟩ := ok
    intro y member
    cases o with
    | none =>
      rcases filterMapM_loop_mem as bs out rest y member with old | ⟨x, inAs, fx⟩
      · exact .inl old
      · exact .inr ⟨x, List.mem_cons_of_mem _ inAs, fx⟩
    | some b =>
      rcases filterMapM_loop_mem as (b :: bs) out rest y member with old | ⟨x, inAs, fx⟩
      · rcases List.mem_cons.mp old with rfl | old
        · exact .inr ⟨a, List.mem_cons_self .., fa⟩
        · exact .inl old
      · exact .inr ⟨x, List.mem_cons_of_mem _ inAs, fx⟩

private theorem mem_of_filterMapM_ok {α β ε : Type} {f : α → Except ε (Option β)}
    {as : List α} {out : List β} (ok : as.filterMapM f = .ok out) :
    ∀ y ∈ out, ∃ x ∈ as, f x = .ok (some y) := fun y member =>
  (filterMapM_loop_mem as [] out ok y member).resolve_left (by simp)

private theorem nodup_map_fst_zip {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.Nodup → ((l₁.zip l₂).map Prod.fst).Nodup
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: as, b :: bs, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, nodup_map_fst_zip as bs (List.nodup_cons.mp h).2⟩
    obtain ⟨p, mp, same⟩ := List.mem_map.mp m
    exact (List.nodup_cons.mp h).1 (same ▸ (List.of_mem_zip mp).1)

/-- The seat candidates of a registry with 64-bit positions are distinct. -/
private theorem getTopSeatCandidates_nodup {config : Config} {u : BeaconState preset fork}
    {pq : .pq ≤ fork} (indexable : u.validators.data.size ≤ 2 ^ 64) :
    (getTopSeatCandidates config u pq).Nodup := by
  unfold getTopSeatCandidates
  dsimp only
  refine List.Nodup.sublist (List.take_sublist _ _) ?_
  refine (List.mergeSort_perm _ _).nodup_iff.mpr (List.Nodup.filter _ ?_)
  refine List.Nodup.map_on (fun i hi j hj same => ?_) List.nodup_range
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have := congrArg UInt64.toNat same
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at this
  exact this

/-- A top seat candidate is a seat candidate. -/
private theorem isSeatCandidate_of_top {config : Config} {u : BeaconState preset fork}
    {pq : .pq ≤ fork} {n : ValidatorIndex} (top : n ∈ getTopSeatCandidates config u pq) :
    isSeatCandidate u pq n = true := by
  unfold getTopSeatCandidates at top
  dsimp only at top
  have := List.mem_of_mem_take top
  rw [List.mem_mergeSort, List.mem_filter] at this
  exact this.2

/-- The seat updates keep the records unique and following activation, ceiling-free. -/
theorem processSeatUpdates_follow {config : Config} {u t : BeaconState preset fork}
    {pq : .pq ≤ fork} (unique : Unique (records u pq)) (held : RecordsFollowActivation u pq)
    (indexable : u.validators.data.size ≤ 2 ^ 64) (live : getCurrentEpoch u < FAR_FUTURE_EPOCH)
    (ok : processSeatUpdates config u pq = .ok t) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept u t ∧
      t.validators.data.size = u.validators.data.size ∧ t.slot = u.slot := by
  unfold processSeatUpdates at ok
  obtain ⟨churn, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨unique, held, .refl _, rfl, rfl⟩
  obtain ⟨outside, outsideOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, movedOk, ok⟩ := bind_ok_iff.mp ok
  have idx : getAttesterIndices u pq = (records u pq).map (·.validatorIndex) := rfl
  -- A holder is an index with a record and a seat.
  have holderIff : ∀ n, n ∈ getSeatHolders u pq ↔
      n ∈ (records u pq).map (·.validatorIndex) ∧ hasSeat u pq n = true := fun n => by
    unfold getSeatHolders
    rw [List.mem_filter, idx]
  -- A newcomer has no record.
  have fresh : ∀ n ∈ (getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·), n ∉ (records u pq).map (·.validatorIndex) := by
    intro n member inIdx
    rw [List.mem_filter] at member
    obtain ⟨top, notHolder⟩ := member
    have notHolder : n ∉ getSeatHolders u pq := by simpa using notHolder
    have cand := isSeatCandidate_of_top top
    unfold isSeatCandidate at cand
    split at cand
    · simp at cand
    rename_i v read
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at cand
    obtain ⟨⟨exitFar, -⟩, (seat | refill) | ⟨-, eligible⟩⟩ := cand
    · exact notHolder ((holderIff n).mpr ⟨inIdx, seat⟩)
    · unfold isRefillCandidate at refill
      rw [read] at refill
      simp at refill
      exact refill.1.1.2 (idx ▸ inIdx)
    · obtain ⟨r, member, rfl⟩ := List.mem_map.mp inIdx
      unfold isEligibleForActivation at eligible
      simp only [Bool.and_eq_true, beq_iff_eq] at eligible
      obtain ⟨w, read', far⟩ := held r member
      obtain rfl := Option.some.inj (read'.symm.trans read)
      have seated := (far eligible.2).2
      apply notHolder ((holderIff _).mpr ⟨inIdx, ?_⟩)
      unfold hasSeat
      rw [getAttesterRecord?_of_unique (fun _ => unique) member, read]
      simp [seated, exitFar, live]
  have nodupNew : ((getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·)).Nodup := (getTopSeatCandidates_nodup indexable).filter _
  obtain ⟨mUnique, mHeld, mKept, mSize, mIdx, mSlot⟩ := moves_follow _ u moved
    (nodupNew.sublist (List.take_sublist _ _)) (fun n m => fresh n (List.mem_of_mem_take m))
    unique held movedOk
  have apart : ∀ k, ∀ a ∈ ((getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·)).take k, ∀ b ∈ ((getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·)).drop k, a ≠ b := fun k => by
    have := List.take_append_drop k ((getTopSeatCandidates config u pq).filter
      (!(getSeatHolders u pq).contains ·))
    rw [← this] at nodupNew
    exact (List.nodup_append.mp nodupNew).2.2
  obtain ⟨tUnique, tHeld, tKept, tSize, tSlot⟩ := replaces_follow _ moved t
    (nodup_map_fst_zip _ _ (nodupNew.sublist (List.drop_sublist _ _)))
    (fun p member => by
      have first := (List.of_mem_zip member).1
      rw [mIdx, List.mem_append]
      rintro (old | taken)
      · exact fresh p.1 (List.mem_of_mem_drop first) old
      · exact apart _ _ taken _ first rfl)
    (fun p member => by
      have second := (List.of_mem_zip member).2
      obtain ⟨e, inSorted, same⟩ := List.mem_map.mp second
      rw [List.mem_mergeSort] at inSorted
      obtain ⟨x, inHolders, fx⟩ := mem_of_filterMapM_ok outsideOk e inSorted
      obtain ⟨v, found, fx⟩ := bind_ok_iff.mp fx
      have read := getValidator_eq_ok_iff.mp found
      split at fx
      · rename_i cond
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at fx
        subst fx
        subst same
        simp only [Bool.and_eq_true] at cond
        have attesting := cond.2
        unfold isAttestingValidator at attesting
        split at attesting
        · rename_i rec v' _ read'
          rw [read] at read'
          cases read'
          simp only [Bool.and_eq_true, isActiveValidator, decide_eq_true_eq] at attesting
          have inIdx := ((holderIff _).mp (List.mem_filter.mp inHolders).1).1
          refine ⟨by rw [mIdx]; exact List.mem_append_left _ inIdx, ?_⟩
          obtain ⟨w, read'', back⟩ := mKept _ _ read
          refine ⟨w, read'', fun far => ?_⟩
          have low := UInt64.le_iff_toNat_le.mp attesting.1.1.1
          have liveNat := UInt64.lt_iff_toNat_lt.mp live
          rw [back far] at low
          exact absurd low (by omega)
        · simp at attesting
      · simp [pure, Except.pure] at fx)
    mUnique mHeld ok
  exact ⟨tUnique, tHeld, mKept.trans tKept, tSize.trans mSize, tSlot.trans mSlot⟩

/-- A step that keeps the records and the slot, and leaves no activated validator unactivated. -/
structure ActivityStep (s t : BeaconState preset fork) : Prop where
  records : t.attesterRecords = s.attesterRecords
  slot : t.slot = s.slot
  kept : ActivationKept s t

theorem ActivityStep.refl (s : BeaconState preset fork) : ActivityStep s s :=
  ⟨rfl, rfl, .refl s⟩

theorem ActivityStep.trans {s m t : BeaconState preset fork} (one : ActivityStep s m)
    (two : ActivityStep m t) : ActivityStep s t :=
  ⟨two.records.trans one.records, two.slot.trans one.slot, one.kept.trans two.kept⟩

/-- An activity step keeps the records unique and following activation. -/
theorem ActivityStep.follow {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (step : ActivityStep s t) (unique : Unique (Consensus.records s pq))
    (held : RecordsFollowActivation s pq) :
    Unique (Consensus.records t pq) ∧ RecordsFollowActivation t pq := by
  have same : Consensus.records t pq = Consensus.records s pq := by
    simp [Consensus.records, step.records]
  refine ⟨same ▸ unique, held.of_kept step.kept fun r member => same ▸ member⟩

/-- A write of a validator that keeps its activation epoch is an activity step. -/
theorem ActivityStep.of_setValidatorAt {s t : BeaconState preset fork} {position : Nat}
    {old new : Validator} (read : s.validators.data[position]? = some old)
    (same : new.activationEpoch = old.activationEpoch)
    (set : s.setValidatorAt position new = .ok t) : ActivityStep s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, rfl, fun i v found => ?_⟩
  by_cases at_ : i = position
  · subst at_
    obtain rfl := Option.some.inj (read.symm.trans found)
    exact ⟨new, by simp [BeaconState.putValidator, inside], fun far => same ▸ far⟩
  · exact ⟨v, by simpa [BeaconState.putValidator, Ne.symm at_] using found, id⟩

theorem ActivityStep.of_setValidator {s t : BeaconState preset fork} {index : ValidatorIndex}
    {old new : Validator} (read : s.validators.data[index.toNat]? = some old)
    (same : new.activationEpoch = old.activationEpoch)
    (set : s.setValidator index new = .ok t) : ActivityStep s t :=
  .of_setValidatorAt read same (by rwa [← setValidator_eq_setValidatorAt])

/-- Starting an exit keeps the records and every activation epoch. -/
theorem ActivityStep.of_initiateValidatorExit {config : Config} {s t : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config s index = .ok t) :
    ActivityStep s t := by
  obtain ⟨v, found, ⟨-, rfl⟩ | ⟨-, queued, _, _, queue, -, set⟩⟩ := initiateValidatorExit_ok computed
  · exact .refl _
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  have step := ActivityStep.of_setValidator (old := v) (by exact getValidator_eq_ok_iff.mp found)
    (by rfl) set
  refine ActivityStep.trans ?_ step
  exact ⟨rfl, rfl, .of_data rfl⟩

/-- From PQ, a registry entry update keeps the records and every activation epoch. -/
theorem ActivityStep.of_updateRegistryEntryElectra {config : Config} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {epoch : Epoch} {index : Nat}
    (computed : updateRegistryEntryElectra config epoch s index = .ok t) : ActivityStep s t := by
  unfold updateRegistryEntryElectra at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨v, found, computed⟩ := computed
  have read := getValidatorAt_eq_ok_iff.mp found
  split at computed
  · obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
    exact .of_setValidatorAt read (by rfl) (liftAccessor_ok.mp set)
  split at computed
  · obtain ⟨_, -, exited⟩ := bind_ok_iff.mp computed
    exact .of_initiateValidatorExit (liftAccessor_ok.mp exited)
  split at computed
  · rename_i early
    simp only [Bool.and_eq_true, decide_eq_true_eq] at early
    exact absurd early.1 (Nat.not_lt_of_le pq)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact .refl _

/-- The exit of unseated entrants keeps the records and every activation epoch. -/
theorem ActivityStep.of_exitUnseatedEntrants {config : Config} {s t : BeaconState preset fork}
    (computed : exitUnseatedEntrants config s = .ok t) : ActivityStep s t := by
  unfold exitUnseatedEntrants at computed
  refine foldlM_ok_rel ActivityStep ActivityStep.refl (fun one two => one.trans two)
    (fun w position w' step => ?_) computed
  obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
  have read := getValidatorAt_eq_ok_iff.mp found
  split at step
  · obtain ⟨_, -, set⟩ := bind_ok_iff.mp step
    exact .of_setValidatorAt read (by rfl) set
  · simp only [pure, Except.pure, Except.ok.injEq] at step
    subst step
    exact .refl _

/-- From PQ, a registry entry update keeps the size of the registry. -/
theorem size_updateRegistryEntryElectra {config : Config} {s t : BeaconState preset fork}
    {epoch : Epoch} {index : Nat}
    (computed : updateRegistryEntryElectra config epoch s index = .ok t) :
    t.validators.data.size = s.validators.data.size := by
  unfold updateRegistryEntryElectra at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨v, -, computed⟩ := computed
  split at computed
  · obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
    exact (sameSizes_setValidatorAt (liftAccessor_ok.mp set)).1
  split at computed
  · obtain ⟨_, -, exited⟩ := bind_ok_iff.mp computed
    exact (sameSizes_initiateValidatorExit (liftAccessor_ok.mp exited)).1
  split at computed
  · exact (sameSizes_setValidatorAt (liftAccessor_ok.mp computed)).1
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    rw [computed]

/-- From PQ, the registry updates keep the records unique and following activation, with no
ceiling: their prune keeps a sublist, the registry pass and the exits of unseated entrants write
no record and no activation, and the seat updates move only validators with no record. -/
theorem processRegistryUpdates_follow {config : Config} {s t : BeaconState preset fork}
    (pq : .pq ≤ fork) (unique : Unique (records s pq)) (held : RecordsFollowActivation s pq)
    (indexable : s.validators.data.size ≤ 2 ^ 64) (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (computed : processRegistryUpdates config s = .ok t) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept s t ∧
      t.slot = s.slot := by
  simp only [processRegistryUpdates, pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨pruned, prunedOk, updated, pass, seated, seatedOk, exited⟩ := computed
  obtain ⟨sub, -, -, prunedSlot, prunedValidators⟩ := pruneAttesterRecords_records prunedOk
  have pUnique : Unique (records pruned pq) := unique.sublist sub
  have pHeld : RecordsFollowActivation pruned pq :=
    held.of_kept (.of_data (congrArg (·.data) prunedValidators)) fun r member => sub.subset member
  have passStep : ActivityStep pruned updated :=
    foldlM_ok_rel ActivityStep ActivityStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_updateRegistryEntryElectra pq ok) pass
  have passSize : updated.validators.data.size = pruned.validators.data.size :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => b.validators.data.size = a.validators.data.size)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => size_updateRegistryEntryElectra ok) pass
  obtain ⟨uUnique, uHeld⟩ := passStep.follow pUnique pHeld
  have uEpoch : getCurrentEpoch updated = getCurrentEpoch s := by
    simp only [getCurrentEpoch, passStep.slot, prunedSlot]
  obtain ⟨sUnique, sHeld, sKept, -, seatSlot⟩ := processSeatUpdates_follow uUnique uHeld
    (by rw [passSize, prunedValidators]; exact indexable) (uEpoch ▸ live) seatedOk
  have exitStep := ActivityStep.of_exitUnseatedEntrants exited
  obtain ⟨tUnique, tHeld⟩ := exitStep.follow sUnique sHeld
  refine ⟨tUnique, tHeld, ?_, ?_⟩
  · exact (ActivationKept.of_data (congrArg (·.data) prunedValidators)).trans
      (passStep.kept.trans (sKept.trans exitStep.kept))
  · rw [exitStep.slot, seatSlot, passStep.slot, prunedSlot]

/-- An attesting validator has a record, and its activation epoch has come. -/
theorem attesting_facts {s : BeaconState preset fork} {pq : .pq ≤ fork} {i : ValidatorIndex}
    {e : Epoch} (attesting : isAttestingValidator s pq i e = true) :
    i ∈ (records s pq).map (·.validatorIndex) ∧
      ∃ v, s.validators.data[i.toNat]? = some v ∧ v.activationEpoch ≤ e ∧ e < v.exitEpoch := by
  unfold isAttestingValidator at attesting
  split at attesting
  · rename_i r v found read
    simp only [Bool.and_eq_true, isActiveValidator, decide_eq_true_eq] at attesting
    unfold getAttesterRecord? at found
    rw [← Array.find?_toList] at found
    refine ⟨List.mem_map.mpr ⟨r, List.mem_of_find?_eq_some found, ?_⟩, v, read, attesting.1.1.1,
      attesting.1.1.2⟩
    simpa using List.find?_some found
  · simp at attesting

/-- The result of a fold that keeps its value or takes the entry is the start or an entry. -/
private theorem foldl_keep_or_take {α : Type} (f : Option α → α → Option α)
    (step : ∀ b x, f b x = some x ∨ f b x = b) :
    ∀ (l : List α) (init : Option α) (e : α), l.foldl f init = some e → init = some e ∨ e ∈ l
  | [], init, e, h => .inl h
  | x :: xs, init, e, h => by
    rw [List.foldl_cons] at h
    rcases foldl_keep_or_take f step xs _ e h with first | inner
    · rcases step init x with took | kept
      · exact .inr (Option.some.inj (took.symm.trans first) ▸ List.mem_cons_self ..)
      · exact .inl (kept.symm.trans first)
    · exact .inr (List.mem_cons_of_mem _ inner)

/-- A replacement of the smallest holder by a validator with no record keeps the records unique
and following activation. -/
theorem replaceSmallest_follow {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {balance : Gwei} {won : Bool}
    (unique : Unique (records s pq)) (held : RecordsFollowActivation s pq)
    (fresh : index ∉ (records s pq).map (·.validatorIndex))
    (ok : replaceSmallestAttestingValidator config s pq index balance = .ok (t, won)) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept s t ∧
      t.slot = s.slot := by
  unfold replaceSmallestAttestingValidator at ok
  obtain ⟨churn, -, ok⟩ := bind_ok_iff.mp ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact ⟨unique, held, .refl _, rfl⟩
  obtain ⟨replaceable, mapped, ok⟩ := bind_ok_iff.mp ok
  split at ok
  rotate_left
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact ⟨unique, held, .refl _, rfl⟩
  rename_i smallest smallestBalance best
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact ⟨unique, held, .refl _, rfl⟩
  obtain ⟨t', replace, last⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at last
  obtain ⟨rfl, -⟩ := last
  -- The smallest holder is a replaceable validator: it attests at the current epoch.
  have inList : (smallest, smallestBalance) ∈ replaceable :=
    (foldl_keep_or_take _ (fun b x => by
      split
      · exact .inl rfl
      · split <;> simp) replaceable none _ best).resolve_left (by simp)
  obtain ⟨holder, member, made⟩ := mapM_ok_mem mapped _ inList
  obtain ⟨_, -, made⟩ := bind_ok_iff.mp made
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at made
  obtain ⟨rfl, -⟩ := made
  unfold getReplaceableValidatorIndices at member
  have attesting := (mem_getActiveValidatorIndices_pq pq).mp (List.mem_filter.mp member).1
  obtain ⟨inIdx, v, read, low, high⟩ := attesting_facts attesting
  obtain ⟨tUnique, tHeld, kept, -⟩ := replaceAttestingValidator_follow unique held fresh inIdx
    ⟨v, read, fun far => by
      have a := UInt64.le_iff_toNat_le.mp low
      have b := UInt64.lt_iff_toNat_lt.mp high
      have c := v.exitEpoch.toNat_lt
      rw [far] at a
      change 2 ^ 64 - 1 ≤ _ at a
      omega⟩ replace
  obtain ⟨-, -, -, -, -, -, -, -, slot⟩ := replaceAttestingValidator_records fresh inIdx replace
  exact ⟨tUnique, tHeld, kept, slot⟩

/-- A top-up keeps the records unique and following activation, with its refill. -/
theorem applyTopUp_follow {config : Config} {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    (unique : Unique (records s pq)) (held : RecordsFollowActivation s pq)
    (ok : applyTopUp config s pq index amount = .ok t) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept s t ∧
      t.slot = s.slot := by
  unfold applyTopUp at ok
  obtain ⟨raised, raisedOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, _, raisedEq⟩ := increaseBalance_eq_ok_iff.mp raisedOk
  have sameRecords : records raised pq = records s pq := by rw [raisedEq]; rfl
  have sameSlot : raised.slot = s.slot := by rw [raisedEq]; rfl
  have kept : ActivationKept s raised := .of_data (by rw [raisedEq]; rfl)
  have rUnique : Unique (records raised pq) := sameRecords ▸ unique
  have rHeld : RecordsFollowActivation raised pq :=
    held.of_kept kept fun r member => sameRecords ▸ member
  split at ok
  rotate_left
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨rUnique, rHeld, kept, sameSlot⟩
  rename_i refill
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨t', won⟩, replaced, last⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at last
  subst last
  have fresh : index ∉ (records raised pq).map (·.validatorIndex) := by
    intro inIdx
    unfold isRefillCandidate at refill
    split at refill
    · exact absurd refill (by simp)
    · have contained : (getAttesterIndices raised pq).contains index = true :=
        List.elem_eq_true_of_mem inIdx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at refill
      rw [contained] at refill
      exact absurd refill.1.1.2 (by simp)
  obtain ⟨tUnique, tHeld, tKept, tSlot⟩ := replaceSmallest_follow rUnique rHeld fresh replaced
  exact ⟨tUnique, tHeld, kept.trans tKept, tSlot.trans sameSlot⟩

/-! ## The upgrade to PQ -/

/-- Each record of the upgrade names a validator of the registry that stays active from the
upgrade epoch on: its activation epoch is at most that epoch, and its exit is after it. -/
private theorem upgradeToPq_record {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {r : AttesterRecord} (member : r ∈ records post (by decide)) :
    r.attesterActivationEpoch = GENESIS_EPOCH ∧ r.attesterExitEpoch = FAR_FUTURE_EPOCH ∧
      ∃ w, post.validators.data[r.validatorIndex.toNat]? = some w ∧
        w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ getCurrentEpoch pre < w.exitEpoch := by
  have computed := upgradeToPq_attesterRecords ok
  obtain ⟨-, -, each⟩ := computeAttesterRecords_spec computed
  obtain ⟨act, exit, registered, v, found, active⟩ := each r (by simpa [records] using member)
  obtain ⟨size, assigned⟩ := computeValidators_spec (upgradeToPq_validators ok)
  have inside : r.validatorIndex.toNat < pre.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp found).1
  have inPost : r.validatorIndex.toNat < post.validators.data.size := size ▸ inside
  have atPre : pre.validators.data[r.validatorIndex.toNat] = v := by
    simpa [Array.getElem?_eq_getElem inside] using found
  have eq := upgradePqValidator_eq (assigned _ inside inPost)
  rw [atPre] at eq
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have exitLt := v.exitEpoch.toNat_lt
  have actLt : v.activationEpoch.toNat < 2 ^ 64 - 1 := by
    have := UInt64.le_iff_toNat_le.mp active.1
    have := UInt64.lt_iff_toNat_lt.mp active.2
    omega
  refine ⟨act, exit, post.validators.data[r.validatorIndex.toNat], by simp [inPost], ?_⟩
  rw [eq]
  have registeredTrue : (pqRegisteredIndices pre).contains r.validatorIndex.toNat = true :=
    Std.TreeSet.contains_iff_mem.mpr registered
  simp only [registeredTrue, ite_true]
  split
  · refine ⟨fun far => ?_, active.2⟩
    simp only [UInt64.min_def] at far
    split at far
    · have := congrArg UInt64.toNat far
      omega
    · have := congrArg UInt64.toNat far
      have := UInt64.lt_iff_toNat_lt.mp active.2
      omega
  · exact ⟨fun far => by have := congrArg UInt64.toNat far; omega, active.2⟩

/-- The records of the upgrade name distinct validators, in increasing index order. -/
theorem attesterRecordsUnique_of_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.AttesterRecordsUnique := by
  intro pq
  obtain ⟨-, ordered, -⟩ := computeAttesterRecords_spec (upgradeToPq_attesterRecords ok)
  have nodup : ((post.attesterRecords (by decide)).data.toList.map
      (·.validatorIndex.toNat)).Nodup := ordered.nodup
  unfold getAttesterIndices
  have mapped : (((post.attesterRecords (by decide)).data.toList.map (·.validatorIndex)).map
      UInt64.toNat).Nodup := by simpa [List.map_map, Function.comp_def] using nodup
  exact List.Nodup.of_map _ mapped

/-- After the upgrade, every record names a validator of the registry that is activated. -/
theorem RecordsFollowActivation.of_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    RecordsFollowActivation post (by decide) := fun _ member =>
  let ⟨_, _, w, found, activated, _⟩ := upgradeToPq_record ok member
  ⟨w, found, fun far => absurd far activated⟩

/-- The records of the upgrade are well formed: at most `MAX_ACTIVE_VALIDATORS`, all holding a
seat, of distinct validators that are activated and do not exit before the upgrade epoch. -/
theorem RecordsWellFormed.of_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    RecordsWellFormed config post (by decide) := by
  have computed := upgradeToPq_attesterRecords ok
  obtain ⟨few, -, -⟩ := computeAttesterRecords_spec computed
  have slot : getCurrentEpoch post = getCurrentEpoch pre := by
    unfold upgradeToPq at ok
    obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
    dsimp only at ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq] at ok
      obtain ⟨_, -, _, -, rfl⟩ := ok
      rfl
    · simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  refine ⟨attesterRecordsUnique_of_upgradeToPq ok, fun r member => ?_, fun _ member => ?_, ?_⟩
  · obtain ⟨-, -, w, found, -⟩ := upgradeToPq_record ok member
    exact (Array.getElem?_eq_some_iff.mp found).1
  · obtain ⟨-, -, w, found, activated, -⟩ := upgradeToPq_record ok member
    exact ⟨w, found, activated⟩
  · refine AttesterRecords.Bound3.of_seats (fun r member => (upgradeToPq_record ok member).2.1)
      (by simpa [records] using few) fun r member => ?_
    obtain ⟨-, -, w, found, -, late⟩ := upgradeToPq_record ok member
    simp only [exitOf, found, Option.map_some, Option.getD_some, slot]
    have := UInt64.lt_iff_toNat_lt.mp late
    omega


/-! ## Records kept -/

/-- From PQ, the attester records are unique and each follows the activation of its validator. -/
def RecordsKept (s : BeaconState preset fork) (pq : .pq ≤ fork) : Prop :=
  s.AttesterRecordsUnique ∧ RecordsFollowActivation s pq

/-- A step that keeps the records and leaves no activated validator unactivated keeps them. -/
theorem RecordsKept.of_same {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (holds : RecordsKept s pq) (same : t.attesterRecords = s.attesterRecords)
    (kept : ActivationKept s t) : RecordsKept t pq := by
  have list : records t pq = records s pq := by simp [records, same]
  refine ⟨fun pq' => ?_, holds.2.of_kept kept fun r member => list ▸ member⟩
  unfold getAttesterIndices
  rw [same]
  exact holds.1 pq'

/-- Before PQ a state has no records, so they are kept. -/
theorem RecordsKept.of_lt {s : BeaconState preset fork} (before : fork < .pq) :
    ∀ pq, RecordsKept s pq :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- The records of the upgrade are kept. -/
theorem RecordsKept.of_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    RecordsKept post (by decide) :=
  ⟨attesterRecordsUnique_of_upgradeToPq ok, RecordsFollowActivation.of_upgradeToPq ok⟩

end

end EthLib.Consensus
