module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Base.Proofs.Uint64
public import Mathlib.Data.List.TakeWhile

/-!
# Proofs: the guide's priority order covers the source-timely singles

From PQ an honest proposer passes its single attestations to `computeBlockAttestations` in the
guide's priority order (pq `validator.md`:348–361 at 71f90794f): the previous slot first, then the
singles still timely for the source flag, then the rest.

The guide does not order slots within one class, so a bound that holds for every such order covers
only what the order fixes: the singles still timely for the source flag.

* `GuideOrdered`: the classes of the singles never decrease along the list.
* `mem_timelySingles_of_guideOrdered`: under that order every timely single is in the timely prefix.
* `computeBlockAttestations_covers_timely`: the block covers a prefix of the timely singles that
  holds as many eligible pairs as the signature cap allows, up to all of them.
* `computeBlockAttestations_covers_timely_or_collision`: the same cover, or a data root collision.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset}

/-- A single is still timely for the source flag at the slot of a state.

Its inclusion delay is at most `integer_squareroot(SLOTS_PER_EPOCH)`. -/
def timelyAt (state : BeaconState preset .pq) (single : SingleAttestationPq) : Bool :=
  state.slot.toNat ≤ single.data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat.sqrt

/-- The guide's priority class of a single at the slot of a state (pq `validator.md`:355–358).

Class 0 is the previous slot, class 1 the other singles still timely for the source flag, class 2
the rest with a target in the previous epoch, and class 3 the rest. -/
def guideClass (state : BeaconState preset .pq) (single : SingleAttestationPq) : ℕ :=
  if state.slot.toNat = single.data.slot.toNat + 1 then 0
  else if timelyAt state single then 1
  else if computeEpochAtSlot preset single.data.slot < getCurrentEpoch state then 2 else 3

/-- The singles follow the guide's order: their classes never decrease along the list.

The guide orders no slots within one class, so this is all its order fixes across slots. -/
def GuideOrdered (state : BeaconState preset .pq) (singles : List SingleAttestationPq) : Prop :=
  singles.Pairwise fun a b => guideClass state a ≤ guideClass state b

/-- The singles before the first one that is no longer timely for the source flag. -/
def timelySingles (state : BeaconState preset .pq) (singles : List SingleAttestationPq) :
    List SingleAttestationPq :=
  singles.takeWhile (timelyAt state)

/-- With at least one slot in an epoch, a single is timely exactly when its class is 0 or 1. -/
theorem timelyAt_iff_guideClass_le (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (state : BeaconState preset .pq) (single : SingleAttestationPq) :
    timelyAt state single = true ↔ guideClass state single ≤ 1 := by
  have root : 1 ≤ preset.SLOTS_PER_EPOCH.toNat.sqrt := Nat.sqrt_pos.mpr positive
  unfold guideClass
  by_cases previous : state.slot.toNat = single.data.slot.toNat + 1
  · simp only [previous, ↓reduceIte, Nat.zero_le, iff_true]
    simp only [timelyAt, decide_eq_true_eq]
    omega
  · simp only [previous, ↓reduceIte]
    by_cases timely : timelyAt state single = true
    · simp [timely]
    · simp only [timely, Bool.false_eq_true, ↓reduceIte, false_iff, not_le]
      split <;> omega

/-- Under the guide's order, every timely single is in the timely prefix.

The timely singles have the two lowest classes, so none follows a single that is not timely. -/
theorem mem_timelySingles_of_guideOrdered (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    (ordered : GuideOrdered state singles) {single : SingleAttestationPq}
    (member : single ∈ singles) (timely : timelyAt state single = true) :
    single ∈ timelySingles state singles := by
  induction singles with
  | nil => exact absurd member List.not_mem_nil
  | cons head tail more =>
    unfold GuideOrdered at ordered
    rw [List.pairwise_cons] at ordered
    unfold timelySingles
    by_cases headTimely : timelyAt state head = true
    · rw [List.takeWhile_cons_of_pos headTimely]
      rcases List.mem_cons.mp member with rfl | inTail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (more ordered.2 inTail)
    · -- The head is in class 2 or 3, and the single, in class 0 or 1, cannot follow it.
      exfalso
      have low := (timelyAt_iff_guideClass_le positive state single).mp timely
      have high : ¬ guideClass state head ≤ 1 :=
        fun le => headTimely ((timelyAt_iff_guideClass_le positive state head).mpr le)
      rcases List.mem_cons.mp member with rfl | inTail
      · exact headTimely timely
      · exact high (Nat.le_trans (ordered.1 single inTail) low)

/-- The eligible pairs of a longer prefix are at most one more. -/
private theorem demandPairs_take_succ_le (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (l : List SingleAttestationPq) (k : ℕ) :
    (demandPairs config checks state (l.take (k + 1))).length ≤
      (demandPairs config checks state (l.take k)).length + 1 := by
  unfold demandPairs
  rw [← List.card_toFinset, ← List.card_toFinset]
  rcases Nat.lt_or_ge k l.length with inside | outside
  · rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some,
      List.filterMap_append, List.toFinset_append]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((List.toFinset_card_le _).trans (by
        simp only [List.filterMap_cons, List.filterMap_nil]; split <;> simp)) _)
  · rw [List.take_of_length_le (by omega), List.take_of_length_le outside]
    exact Nat.le_succ _

/-- The eligible pairs of a prefix are no more than those of a longer prefix. -/
private theorem demandPairs_take_mono (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (l : List SingleAttestationPq) {j k : ℕ} (le : j ≤ k) :
    (demandPairs config checks state (l.take j)).length ≤
      (demandPairs config checks state (l.take k)).length := by
  unfold demandPairs
  rw [← List.card_toFinset, ← List.card_toFinset]
  apply Finset.card_le_card
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  obtain ⟨tail, eq⟩ : ∃ tail, l.take k = l.take j ++ tail :=
    ⟨(l.take k).drop j, by
      have front : (l.take k).take j = l.take j := by
        rw [List.take_take, Nat.min_eq_left le]
      rw [← front, List.take_append_drop]⟩
  rw [eq, List.filterMap_append]
  exact List.mem_append_left _ hx

/-- Some prefix of a list holds exactly `n` eligible pairs, for each `n` up to all of them. -/
private theorem exists_take_demandPairs (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (l : List SingleAttestationPq) {n : ℕ}
    (le : n ≤ (demandPairs config checks state l).length) :
    ∃ k, (demandPairs config checks state (l.take k)).length = n := by
  induction n with
  | zero => exact ⟨0, by simp [demandPairs]⟩
  | succ n more =>
    -- Grow the prefix one single at a time until the count first passes `n`.
    have reach : ∃ j, n < (demandPairs config checks state (l.take j)).length :=
      ⟨l.length, by rw [List.take_of_length_le (Nat.le_refl _)]; omega⟩
    classical
    obtain ⟨j, spec, minimal⟩ : ∃ j, n < (demandPairs config checks state (l.take j)).length ∧
        ∀ i < j, ¬ n < (demandPairs config checks state (l.take i)).length :=
      ⟨Nat.find reach, Nat.find_spec reach, fun _ lt => Nat.find_min reach lt⟩
    have pos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | pos
      · simp [demandPairs] at spec
      · exact pos
    have below := minimal (j - 1) (Nat.sub_lt pos Nat.one_pos)
    have step := demandPairs_take_succ_le config checks state l (j - 1)
    rw [Nat.sub_add_cancel pos] at step
    exact ⟨j, by omega⟩

/-- The data roots of the eligible pairs of a list are at most its distinct eligible slots.

Eligible singles of one slot have one data, so one root. -/
private theorem roots_le_slots (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (l : List SingleAttestationPq)
    (oneData : ∀ a ∈ l, ∀ b ∈ l, a.data.slot = b.data.slot → a.data = b.data) :
    ((demandPairs config checks state l).map (·.1)).dedup.length ≤
      (l.map fun v => v.data.slot.toNat).toFinset.card := by
  classical
  rw [← List.card_toFinset]
  -- Each root comes from an eligible single, and its slot names it.
  let slotOf : Root → ℕ := fun r =>
    if h : ∃ v ∈ l, collectCheck config checks state v = .ok (some r) then h.choose.data.slot.toNat
    else 0
  apply Finset.card_le_card_of_injOn slotOf
  · intro r hr
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hr
    obtain ⟨⟨r', i⟩, pair, rfl⟩ := hr
    simp only [demandPairs, List.mem_dedup, List.mem_filterMap] at pair
    obtain ⟨v, vIn, hv⟩ := pair
    split at hv <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hv
    obtain ⟨rfl, -⟩ := hv
    rename_i read
    have h : ∃ v ∈ l, collectCheck config checks state v = .ok (some _) := ⟨v, vIn, read⟩
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, slotOf, dite_eq_left h]
    exact ⟨h.choose, h.choose_spec.1, rfl⟩
  · intro r hr r' hr' same
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hr hr'
    obtain ⟨⟨_, _⟩, pair, rfl⟩ := hr
    obtain ⟨⟨_, _⟩, pair', rfl⟩ := hr'
    simp only [demandPairs, List.mem_dedup, List.mem_filterMap] at pair pair'
    obtain ⟨v, vIn, hv⟩ := pair
    obtain ⟨w, wIn, hw⟩ := pair'
    split at hv <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hv
    rename_i read
    split at hw <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hw
    rename_i read'
    obtain ⟨rfl, -⟩ := hv
    obtain ⟨rfl, -⟩ := hw
    have h : ∃ v ∈ l, collectCheck config checks state v = .ok (some _) := ⟨v, vIn, read⟩
    have h' : ∃ v ∈ l, collectCheck config checks state v = .ok (some _) := ⟨w, wIn, read'⟩
    simp only [slotOf, dite_eq_left h, dite_eq_left h'] at same
    -- Two singles of one slot have one data, and the collector reads the root from the data.
    have data := oneData _ h.choose_spec.1 _ h'.choose_spec.1 (UInt64.toNat_inj.mp same)
    have first := (collectCheck_some h.choose_spec.2).2.2.2
    have second := (collectCheck_some h'.choose_spec.2).2.2.2
    rw [data, second] at first
    exact (Except.ok.inj first).symm

/-- The singles of a list that are timely and past lie in at most `integer_squareroot` slots. -/
private theorem slots_le_sqrt (state : BeaconState preset .pq) (l : List SingleAttestationPq)
    (timely : ∀ v ∈ l, timelyAt state v = true) (past : ∀ v ∈ l, v.data.slot < state.slot) :
    (l.map fun v => v.data.slot.toNat).toFinset.card ≤ preset.SLOTS_PER_EPOCH.toNat.sqrt := by
  have sub : (l.map fun v => v.data.slot.toNat).toFinset ⊆
      Finset.Ico (state.slot.toNat - preset.SLOTS_PER_EPOCH.toNat.sqrt) state.slot.toNat := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, vIn, rfl⟩ := hx
    have t := timely v vIn
    have p := UInt64.lt_iff_toNat_lt.mp (past v vIn)
    simp only [timelyAt, decide_eq_true_eq] at t
    rw [Finset.mem_Ico]
    omega
  exact (Finset.card_le_card sub).trans (by simp only [Nat.card_Ico]; omega)

/-- From PQ, the block covers the timely singles of the input up to the signature cap.

The input is any list; under `GuideOrdered` its timely prefix holds every timely single.

A prefix of the timely singles holds as many eligible pairs as the cap allows, up to all of them,
and the block covers each eligible single of that prefix.

The timely slots are at most `integer_squareroot(SLOTS_PER_EPOCH)`, which must fit the attestation
cap. Each single must be for a slot before the state's, and singles of one slot must share data,
as the votes of honest attesters do. -/
theorem computeBlockAttestations_covers_timely {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles = .ok out)
    (within : state.RegistryWithinLimit)
    (unique : state.AttesterRecordsUnique)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (sameData : SameDataAtRoot config checks state singles)
    (timelyFit : preset.SLOTS_PER_EPOCH.toNat.sqrt ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat)
    (past : ∀ v ∈ singles, v.data.slot < state.slot)
    (oneData : ∀ a ∈ singles, ∀ b ∈ singles, a.data.slot = b.data.slot → a.data = b.data) :
    ∃ groups pre, CollectedGroups config checks state singles groups out ∧
      pre <+: timelySingles state singles ∧
      min preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
          (demandPairs config checks state (timelySingles state singles)).length ≤
        (demandPairs config checks state pre).length ∧
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        ∃ g ∈ groups, g.1 = v.data ∧ ∃ m ∈ g.2, m.attesterIndex = v.attesterIndex := by
  set timely := timelySingles state singles with timelyEq
  obtain ⟨k, count⟩ := exists_take_demandPairs config checks state timely
    (Nat.min_le_right preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
      (demandPairs config checks state timely).length)
  -- The input splits after the chosen prefix of its timely singles.
  have split :
      singles = timely.take k ++ (timely.drop k ++ singles.dropWhile (timelyAt state)) := by
    rw [← List.append_assoc, List.take_append_drop, timelyEq, timelySingles,
      List.takeWhile_append_dropWhile]
  have inTimely : ∀ v ∈ timely.take k, v ∈ timely := fun v h => List.mem_of_mem_take h
  have inSingles : ∀ v ∈ timely, v ∈ singles := fun v h => List.takeWhile_subset _ h
  rw [split] at computed sameData
  obtain ⟨groups, collected, covered⟩ := computeBlockAttestations_covers computed within unique
    room (by rw [count]; exact Nat.min_le_left _ _)
    ((roots_le_slots config checks state _ fun a ha b hb =>
      oneData a (inSingles a (inTimely a ha)) b (inSingles b (inTimely b hb))).trans
      ((slots_le_sqrt state _
        (fun v h => List.mem_takeWhile_imp (inTimely v h))
        (fun v h => past v (inSingles v (inTimely v h)))).trans timelyFit))
    sameData
  rw [← split] at collected
  exact ⟨groups, timely.take k, collected, List.take_prefix k timely, count.symm.le, covered⟩

/-- The eligible singles of a list with one data root have one data, or two singles collide.

Two singles of the list then have different data with the same `hash_tree_root`. -/
theorem sameDataAtRoot_or_collision (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (singles : List SingleAttestationPq) :
    SameDataAtRoot config checks state singles ∨
      ∃ a ∈ singles, ∃ b ∈ singles, a.data ≠ b.data ∧
        ∃ r : Root, SszType.hashTreeRoot a.data = .ok r ∧ SszType.hashTreeRoot b.data = .ok r := by
  by_cases same : SameDataAtRoot config checks state singles
  · exact .inl same
  · right
    simp only [SameDataAtRoot, not_forall] at same
    obtain ⟨a, aIn, b, bIn, r, aOk, bOk, differ⟩ := same
    exact ⟨a, aIn, b, bIn, differ, r, (collectCheck_some aOk).2.2.2, (collectCheck_some bOk).2.2.2⟩

/-- The cover of `computeBlockAttestations_covers_timely`, or a data root collision.

A collision is two singles of the input with different data and the same `hash_tree_root`.

The collector groups singles by data root, so a collision is returned instead of assumed away. -/
theorem computeBlockAttestations_covers_timely_or_collision {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles = .ok out)
    (within : state.RegistryWithinLimit)
    (unique : state.AttesterRecordsUnique)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (timelyFit : preset.SLOTS_PER_EPOCH.toNat.sqrt ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat)
    (past : ∀ v ∈ singles, v.data.slot < state.slot)
    (oneData : ∀ a ∈ singles, ∀ b ∈ singles, a.data.slot = b.data.slot → a.data = b.data) :
    (∃ groups pre, CollectedGroups config checks state singles groups out ∧
      pre <+: timelySingles state singles ∧
      min preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
          (demandPairs config checks state (timelySingles state singles)).length ≤
        (demandPairs config checks state pre).length ∧
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        ∃ g ∈ groups, g.1 = v.data ∧ ∃ m ∈ g.2, m.attesterIndex = v.attesterIndex) ∨
      ∃ a ∈ singles, ∃ b ∈ singles, a.data ≠ b.data ∧
        ∃ r : Root, SszType.hashTreeRoot a.data = .ok r ∧ SszType.hashTreeRoot b.data = .ok r :=
  (sameDataAtRoot_or_collision config checks state singles).imp
    (fun sameData => computeBlockAttestations_covers_timely computed within unique room sameData
      timelyFit past oneData) id

end EthLib.Consensus
