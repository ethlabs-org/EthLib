module

public import EthLib.Consensus.Transition.AcSnapshot
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import Mathlib.Order.Interval.Finset.Nat
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the snapshot ring of the available chain, EIP-8453

Logical snapshot number `n` is stored at position `n % 3` of the ring.

It is captured on entry to the last dynasty of the cycle two before it.

Every lookup of it happens before the capture that reuses its position.

These statements are about the dynasty arithmetic only; none of them names a run.

The last ones tie the spec's seat boundary and seat count to the seat numbers.
-/

@[expose] public section

namespace EthLib.Consensus

/-- The capture index is the ring position of the number two ahead of the current one. -/
theorem computeNextAcSnapshotIndex_val (C : {n : UInt64 // 2 ≤ n}) (d : UInt64) :
    (computeNextAcSnapshotIndex C d).val = (d.toNat / C.val.toNat + 2) % 3 := by
  simp [computeNextAcSnapshotIndex]

/-- The last-dynasty test, in natural numbers. -/
theorem isLastAcSnapshotDynasty_iff (C : {n : UInt64 // 2 ≤ n}) (d : UInt64) :
    isLastAcSnapshotDynasty C d = true ↔ d.toNat % C.val.toNat = C.val.toNat - 1 := by
  have one : (1 : UInt64) ≤ C.val := UInt64.le_trans (by decide) C.property
  rw [isLastAcSnapshotDynasty, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod,
    UInt64.toNat_sub_of_le _ _ one, UInt64.toNat_one]

namespace AcSnapshot

/-- The cycle length of the snapshot ring, at least two dynasties. -/
abbrev Cycle := {n : UInt64 // 2 ≤ n}

/-- The cycle length as a natural number. -/
abbrev Cycle.c (C : Cycle) : ℕ := C.val.toNat

/-- The logical snapshot numbers that some lookup reads at dynasty `d`.

Seats read the old and the new number of `d` and, through the previous dynasty, of `d - 1`.

In the last dynasty of a cycle the proposer also reads the number captured on entry. -/
def Read (C : Cycle) (d n : ℕ) : Prop :=
  n = d / C.c ∨ n = d / C.c + 1 ∨ (d % C.c = C.c - 1 ∧ n = d / C.c + 2) ∨
    (1 ≤ d ∧ (n = (d - 1) / C.c ∨ n = (d - 1) / C.c + 1))

/-- The number whose snapshot a seat index `i` reads at dynasty `d`, with `s` seats per dynasty.

Indices below the boundary `(d % c) * s` read the newer number. -/
def seatNumber (C : Cycle) (s d i : ℕ) : ℕ :=
  if i < d % C.c * s then d / C.c + 1 else d / C.c

/-- A cycle has at least two dynasties. -/
private theorem two_le (C : Cycle) : 2 ≤ C.c := by
  have := UInt64.le_iff_toNat_le.mp C.property
  simpa using this

/-- The next dynasty is in the same cycle, one further, or the first of the next cycle. -/
private theorem succ_div_mod {c : ℕ} (positive : 0 < c) (d : ℕ) :
    (d % c + 1 < c ∧ (d + 1) / c = d / c ∧ (d + 1) % c = d % c + 1) ∨
      (d % c = c - 1 ∧ (d + 1) / c = d / c + 1 ∧ (d + 1) % c = 0) := by
  have lt := Nat.mod_lt d positive
  have sum := Nat.div_add_mod d c
  by_cases inside : d % c + 1 < c
  · exact .inl ⟨inside, (Nat.div_mod_unique positive).mpr ⟨by omega, inside⟩⟩
  · refine .inr ⟨by omega, (Nat.div_mod_unique positive).mpr ⟨?_, positive⟩⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Every number read at `d` is at least the current number of `d - 1`. -/
private theorem previous_le (C : Cycle) {d n : ℕ} (read : Read C d n) : (d - 1) / C.c ≤ n := by
  have down : (d - 1) / C.c ≤ d / C.c := Nat.div_le_div_right (by omega)
  rcases read with rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ <;> omega

/-- A capture never overwrites the ring position of another number read at its dynasty.

This is the case `e = d`, which `capture_before_read` leaves out. -/
theorem capture_ne_read (C : Cycle) (d : UInt64) (n : ℕ) (last : isLastAcSnapshotDynasty C d = true)
    (read : Read C d.toNat n) (other : n ≠ d.toNat / C.c + 2) :
    n % 3 ≠ (computeNextAcSnapshotIndex C d).val := by
  have remainder : d.toNat % C.c = C.c - 1 := (isLastAcSnapshotDynasty_iff C d).mp last
  have index : (computeNextAcSnapshotIndex C d).val = (d.toNat / C.c + 2) % 3 :=
    computeNextAcSnapshotIndex_val C d
  rw [index]
  have two := two_le C
  have positive : 0 < C.c := by omega
  have sum := Nat.div_add_mod d.toNat C.c
  -- The previous dynasty is in the same cycle, since `d` is the last of its cycle.
  have previous : (d.toNat - 1) / C.c = d.toNat / C.c :=
    ((Nat.div_mod_unique positive).mpr
      ⟨(by omega : d.toNat % C.c - 1 + C.c * (d.toNat / C.c) = d.toNat - 1), by omega⟩).1
  unfold Read at read
  rw [previous] at read
  generalize d.toNat / C.c = q at *
  omega

/-- A capture before `d` into the position of a number read at `d` holds that number or earlier. -/
theorem capture_before_read (C : Cycle) (d e : UInt64) (n : ℕ) (read : Read C d.toNat n)
    (before : e.toNat < d.toNat) (last : isLastAcSnapshotDynasty C e = true)
    (capture : (computeNextAcSnapshotIndex C e).val = n % 3) : e.toNat / C.c + 2 ≤ n := by
  have remainder : e.toNat % C.c = C.c - 1 := (isLastAcSnapshotDynasty_iff C e).mp last
  have index : (computeNextAcSnapshotIndex C e).val = (e.toNat / C.c + 2) % 3 :=
    computeNextAcSnapshotIndex_val C e
  rw [index] at capture
  have positive : 0 < C.c := by have := two_le C; omega
  have sum := Nat.div_add_mod e.toNat C.c
  -- `d - 1` is at or after the last dynasty `e`, so its cycle is at least that of `e`.
  have cycle : e.toNat / C.c ≤ (d.toNat - 1) / C.c :=
    Nat.div_le_div_right (by omega)
  have floor := previous_le C read
  generalize e.toNat / C.c = k at *
  omega

/-- A number from two on is read only at or after the dynasty that captures it. -/
theorem read_after_capture (C : Cycle) (d n : ℕ) (read : Read C d n) (two : 2 ≤ n) :
    (n - 1) * C.c - 1 ≤ d := by
  have positive : 0 < C.c := by have := two_le C; omega
  have sum := Nat.div_add_mod d C.c
  have up : (d - 1) / C.c ≤ d / C.c := Nat.div_le_div_right (by omega)
  -- Every number read is at most one past the current number, except the captured one.
  have bound : n ≤ d / C.c + 1 ∨ (d % C.c = C.c - 1 ∧ n = d / C.c + 2) := by
    rcases read with rfl | rfl | captured | ⟨-, rfl | rfl⟩
    · omega
    · omega
    · exact .inr captured
    · omega
    · omega
  rcases bound with bound | ⟨remainder, rfl⟩
  · have := Nat.mul_le_mul_right C.c (show n - 1 ≤ d / C.c by omega)
    rw [Nat.mul_comm (d / C.c)] at this
    omega
  · rw [show d / C.c + 2 - 1 = d / C.c + 1 by omega, Nat.add_mul, Nat.one_mul,
      Nat.mul_comm (d / C.c)]
    omega

/-- From one dynasty to the next, a seat index keeps its number or moves to the next one. -/
theorem seatNumber_succ (C : Cycle) (s d i : ℕ) :
    seatNumber C s (d + 1) i = seatNumber C s d i ∨
      seatNumber C s (d + 1) i = seatNumber C s d i + 1 := by
  have positive : 0 < C.c := by have := two_le C; omega
  unfold seatNumber
  rcases succ_div_mod positive d with ⟨-, div, mod⟩ | ⟨-, div, mod⟩
  · rw [div, mod, Nat.succ_mul]
    split_ifs <;> omega
  · rw [div, mod, Nat.zero_mul]
    split_ifs <;> omega

/-- The indices of the committee that move to the newer number are the `s` from the boundary. -/
theorem seatNumber_succ_ne_iff (C : Cycle) (s d i : ℕ) (inside : i < C.c * s) :
    seatNumber C s (d + 1) i ≠ seatNumber C s d i ↔ d % C.c * s ≤ i ∧ i < d % C.c * s + s := by
  have positive : 0 < C.c := by have := two_le C; omega
  unfold seatNumber
  rcases succ_div_mod positive d with ⟨-, div, mod⟩ | ⟨remainder, div, mod⟩
  · rw [div, mod, Nat.succ_mul]
    split_ifs <;> omega
  · -- The rollover moves the top indices, which end at the committee size.
    have whole : d % C.c * s + s = C.c * s := by
      rw [remainder, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel positive]
    rw [div, mod, Nat.zero_mul]
    split_ifs <;> omega

/-- With committee size `c * s`, each dynasty moves exactly `s` seat indices. -/
theorem card_seatNumber_changed (C : Cycle) (s d : ℕ) :
    ((Finset.range (C.c * s)).filter fun i => seatNumber C s (d + 1) i ≠ seatNumber C s d i).card =
      s := by
  have positive : 0 < C.c := by have := two_le C; omega
  have top : d % C.c * s + s ≤ C.c * s := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right s (Nat.mod_lt d positive)
  have moved : ((Finset.range (C.c * s)).filter fun i =>
      seatNumber C s (d + 1) i ≠ seatNumber C s d i) =
        Finset.Ico (d % C.c * s) (d % C.c * s + s) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · exact fun ⟨inside, changed⟩ => (seatNumber_succ_ne_iff C s d i inside).mp changed
    · intro range
      exact ⟨by omega, (seatNumber_succ_ne_iff C s d i (by omega)).mpr range⟩
  rw [moved, Nat.card_Ico]
  omega

/-- After dynasty `n₀ * c`, every number read is at least `n₀`. -/
theorem read_retired (C : Cycle) (d n n₀ : ℕ) (read : Read C d n) (after : n₀ * C.c < d) :
    n₀ ≤ n := by
  have positive : 0 < C.c := by have := two_le C; omega
  have floor := previous_le C read
  have cycle : n₀ ≤ (d - 1) / C.c := (Nat.le_div_iff_mul_le positive).mpr (by omega)
  omega

/-- A committee of `T` seats gives each dynasty of the snapshot cycle `s` seat indices.

It is not yet proved for any preset; the mainnet and minimal instances await the port. -/
structure SeatsPerDynasty (C : Cycle) (T : UInt64) (s : ℕ) : Prop where
  -- The presets' divisibility rule for the head-vote and payload timeliness committees.
  --
  -- The presets have no committee parameters of the snapshot ring yet.
  committee : T.toNat = C.c * s

/-- For every committee size, the boundary index is the cycle offset times the seats per dynasty. -/
theorem snapshotBoundaryIndex_toNat (C : Cycle) (d T : UInt64) :
    (snapshotBoundaryIndex C d T).toNat = d.toNat % C.c * (T.toNat / C.c) := by
  have positive : 0 < C.c := by have := two_le C; omega
  have offset : d.toNat % C.c < C.c := Nat.mod_lt _ positive
  have share : C.c * (T.toNat / C.c) ≤ T.toNat := Nat.mul_div_le T.toNat C.c
  -- The product is at most the committee size, so it stays below the word size.
  have fits : d.toNat % C.c * (T.toNat / C.c) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ offset.le) share) T.toNat_lt
  rw [snapshotBoundaryIndex, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div,
    Nat.mod_eq_of_lt fits]

/-- An index at or above the boundary reads the old number, and one below it the new number.

It reads only the quotient: the committee gives each dynasty `s` indices. -/
theorem snapshotBoundaryIndex_le_iff (C : Cycle) (d T : UInt64) (s : ℕ) (i : UInt64)
    (seats : SeatsPerDynasty C T s) :
    (snapshotBoundaryIndex C d T ≤ i ↔ seatNumber C s d.toNat i.toNat = d.toNat / C.c) ∧
      (i < snapshotBoundaryIndex C d T ↔
        seatNumber C s d.toNat i.toNat = d.toNat / C.c + 1) := by
  have positive : 0 < C.c := by have := two_le C; omega
  have share : T.toNat / C.c = s := by
    rw [seats.committee, Nat.mul_div_cancel_left _ positive]
  have boundary := snapshotBoundaryIndex_toNat C d T
  rw [share] at boundary
  rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, boundary]
  unfold seatNumber
  constructor <;> split_ifs <;> omega

/-- For one dynasty, the seat count is the old draws at the old number and new at the new.

It reads only the quotient: the committee gives each dynasty `s` indices. -/
theorem countSnapshotSeats_eq (C : Cycle) (d T : UInt64) (s : ℕ)
    (oldIndices newIndices : List UInt64) (seats : SeatsPerDynasty C T s) :
    countSnapshotSeats C d T oldIndices newIndices =
      oldIndices.countP (fun i => seatNumber C s d.toNat i.toNat = d.toNat / C.c) +
        newIndices.countP (fun i => seatNumber C s d.toNat i.toNat = d.toNat / C.c + 1) := by
  unfold countSnapshotSeats
  dsimp only
  congr 1
  · refine List.countP_congr fun i _ => ?_
    simp only [ge_iff_le, decide_eq_true_eq]
    exact (snapshotBoundaryIndex_le_iff C d T s i seats).1
  · refine List.countP_congr fun i _ => ?_
    simp only [decide_eq_true_eq]
    exact (snapshotBoundaryIndex_le_iff C d T s i seats).2

/-- The selector returns the current number, the next, or in a last dynasty the one after. -/
private theorem getProposerSnapshotNumber_cases {C : Cycle} {dynasty epoch finalizedEpoch : UInt64}
    {seedEpochs : Vector UInt64 3} {n : UInt64}
    (selected : getProposerSnapshotNumber C dynasty epoch finalizedEpoch seedEpochs = .ok n) :
    n = dynasty / C.val ∨ n = dynasty / C.val + 1 ∨
      (isLastAcSnapshotDynasty C dynasty = true ∧ n = dynasty / C.val + 2) := by
  unfold getProposerSnapshotNumber at selected
  simp only [bind, Except.bind, pure, Except.pure] at selected
  -- Each eligibility test either fails, which returns no number, or gives a Boolean.
  generalize (if finalizedEpoch ≤ seedEpochs[Fin.ofNat 3 (dynasty / C.val + 1).toNat] then
      Except.ok false else _ : Except Base.ArithError Bool) = second at selected
  generalize (if finalizedEpoch ≤ seedEpochs[Fin.ofNat 3 (dynasty / C.val + 2).toNat] then
      Except.ok false else _ : Except Base.ArithError Bool) = first at selected
  rcases second with _ | (_ | _) <;> rcases first with _ | (_ | _) <;>
    cases last : isLastAcSnapshotDynasty C dynasty <;>
    simp only [last, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at selected <;>
    first
      | exact .inl selected.symm
      | exact .inr (.inl selected.symm)
      | exact .inr (.inr ⟨rfl, selected.symm⟩)

/-- A snapshot number that the proposer selector returns at a dynasty is read there.

Its reader is the proposer agreement H1, which is not built yet.

An upstream change that carries this theorem must also carry that reader. -/
theorem getProposerSnapshotNumber_read (C : Cycle) (dynasty epoch finalizedEpoch : UInt64)
    (seedEpochs : Vector UInt64 3) (n : UInt64)
    (selected : getProposerSnapshotNumber C dynasty epoch finalizedEpoch seedEpochs = .ok n) :
    Read C dynasty.toNat n.toNat := by
  have positive : 0 < C.c := by have := two_le C; omega
  have quotient : (dynasty / C.val).toNat = dynasty.toNat / C.c := UInt64.toNat_div _ _
  -- The quotient is at most half the word, so adding two to it does not wrap.
  have half : dynasty.toNat / C.c + 2 < 2 ^ 64 := by
    have := Nat.div_le_div_left (two_le C) (by omega : 0 < 2) (a := dynasty.toNat)
    have := dynasty.toNat_lt
    omega
  rcases getProposerSnapshotNumber_cases selected with rfl | rfl | ⟨last, rfl⟩
  · exact .inl quotient
  · refine .inr (.inl ?_)
    rw [UInt64.toNat_add, quotient, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  · refine .inr (.inr (.inl ⟨(isLastAcSnapshotDynasty_iff C dynasty).mp last, ?_⟩))
    rw [UInt64.toNat_add, quotient, Nat.mod_eq_of_lt (by simpa using half)]
    rfl

/-- A successful capture writes only the next ring entry.

That entry has the weights at the epoch, a zero seed, and the next epoch as its seed epoch.

Its reader is A0, which adds the caller's last-dynasty guard and is not built yet.

An upstream change that carries this theorem must also carry that reader. -/
theorem updateAcSnapshots_frame {preset : Preset} (C : Cycle) (dynasty : UInt64) (epoch : Epoch)
    (validators : Array Validator) (snapshots r : Vector (AcSnapshot preset) 3)
    (captured : updateAcSnapshots preset C dynasty epoch validators snapshots = .ok r) :
    (∀ j : Fin 3, j ≠ computeNextAcSnapshotIndex C dynasty → r[j] = snapshots[j]) ∧
      ∃ weights, getAcWeights preset validators epoch = .ok weights ∧
        r[computeNextAcSnapshotIndex C dynasty].weights = weights ∧
        r[computeNextAcSnapshotIndex C dynasty].seed = Vector.replicate 32 0 ∧
        r[computeNextAcSnapshotIndex C dynasty].seedEpoch.toNat = epoch.toNat + 1 := by
  unfold updateAcSnapshots at captured
  cases weighed : getAcWeights preset validators epoch with
  | error _ => simp [weighed, bind, Except.bind] at captured
  | ok weights =>
    cases next : Base.Uint64.addChecked epoch 1 with
    | error _ => simp [weighed, next, bind, Except.bind, Except.mapError] at captured
    | ok seedEpoch =>
      simp only [weighed, next, bind, Except.bind, Except.mapError, pure, Except.pure,
        Except.ok.injEq] at captured
      subst captured
      have sum := (Base.Uint64.addChecked_ok_iff.mp next).2
      refine ⟨fun j other => ?_, weights, rfl, ?_, ?_, ?_⟩
      · exact Vector.getElem_set_ne _ _ fun same => other (Fin.ext same.symm)
      all_goals simp [sum]

/-- A successful seal update changes at most the seed of the next ring entry.

Work in progress, preserved at the pause; its reader A0 is not built. -/
theorem processAcSnapshotSeedUpdate_frame (preset : Preset) (C : Cycle) (dynasty : UInt64) (epoch : Epoch)
    (mixes : Vector Base.Bytes32 preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (snapshots r : Vector (AcSnapshot preset) 3)
    (h : processAcSnapshotSeedUpdate preset C dynasty epoch mixes snapshots = .ok r) :
      (∀ j : Fin 3, j ≠ computeNextAcSnapshotIndex C dynasty → r[j] = snapshots[j]) ∧
        (r[computeNextAcSnapshotIndex C dynasty] = snapshots[computeNextAcSnapshotIndex C dynasty] ∨
          (isLastAcSnapshotDynasty C dynasty = true ∧
            epoch = snapshots[computeNextAcSnapshotIndex C dynasty].seedEpoch ∧
            ∃ seed, readCircular mixes snapshots[computeNextAcSnapshotIndex C dynasty].seedEpoch =
                .ok seed ∧
              r[computeNextAcSnapshotIndex C dynasty] =
                { snapshots[computeNextAcSnapshotIndex C dynasty] with seed })) := by
  unfold processAcSnapshotSeedUpdate at h
  cases last : isLastAcSnapshotDynasty C dynasty
  · simp [last, pure, Except.pure] at h
    subst h; exact ⟨fun _ _ => rfl, .inl rfl⟩
  · by_cases same : epoch = snapshots[computeNextAcSnapshotIndex C dynasty].seedEpoch
    · cases read : readCircular mixes snapshots[computeNextAcSnapshotIndex C dynasty].seedEpoch with
      | error _ =>
        simp only [Fin.getElem_fin] at read
        simp [last, same, read, bind, Except.bind] at h
      | ok seed =>
        simp only [Fin.getElem_fin] at read
        simp [last, same, read, bind, Except.bind, pure, Except.pure] at h
        subst h
        refine ⟨fun j other => Vector.getElem_set_ne _ _ fun e => other (Fin.ext e.symm), .inr ⟨rfl, same, seed, rfl, by simp⟩⟩
    · simp only [Fin.getElem_fin] at same
      simp [last, same, pure, Except.pure, bind, Except.bind] at h
      subst h; exact ⟨fun _ _ => rfl, .inl rfl⟩

end AcSnapshot

end EthLib.Consensus
