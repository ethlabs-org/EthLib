module

public import EthLib.Consensus.Transition.EpochUpdates
public import EthLib.Consensus.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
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
epoch is `FAR_FUTURE_EPOCH` has records only with attester activation `FAR_FUTURE_EPOCH`. -/
def RecordsFollowActivation (s : BeaconState preset fork) (pq : .pq ≤ fork) : Prop :=
  ∀ r ∈ records s pq, ∃ v, s.validators.data[r.validatorIndex.toNat]? = some v ∧
    (v.activationEpoch = FAR_FUTURE_EPOCH → r.attesterActivationEpoch = FAR_FUTURE_EPOCH)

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

end

end EthLib.Consensus
