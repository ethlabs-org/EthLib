module

public import EthLib.Consensus.Proofs.HonestBlock
public import EthLib.Consensus.Proofs.HonestBlockAttestations
import EthLib.Base.Proofs.Forall2
public import EthLib.Base.Proofs.Uint64
public import Mathlib.Data.List.TakeWhile

/-!
# Proofs: the guide's priority order covers the source-timely singles

From PQ an honest proposer passes its singles to `computeBlockAttestations` in the guide's order.

That order is in pq `validator.md`:348–361 at 71f90794f.

It puts the previous slot first, then the singles still timely for the source flag, then the rest.

The guide does not order slots within one class.

So a bound that holds for every such order covers only what the order fixes.

That is the singles still timely for the source flag.

* `GuideOrdered`: the classes of the singles never decrease along the list.
* `mem_timelySingles_of_guideOrdered`: under that order every timely single is in the timely prefix.
* `computeBlockAttestations_covers_timely`: the block covers a prefix of the timely singles.
  The prefix holds as many eligible pairs as the signature budget allows, up to all of them.
  The budget is the signature cap less the signatures of the block's attester slashings.
* `computeBlockAttestations_covers_timely_or_collision`: the same cover, or a data root collision.
* `processBlock_honestBlock_gathersTimely`: the covered timely prefix is flagged, or a collision.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Bls

variable {preset : Preset}

/-- A single is still timely for the source flag at the slot of a state.

Its inclusion delay is at most `integer_squareroot(SLOTS_PER_EPOCH)`. -/
def timelyAt (state : BeaconState preset .pq) (single : SingleAttestationPq) : Bool :=
  state.slot.toNat ≤ single.data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat.sqrt

/-- The guide's priority class of a single at the slot of a state (pq `validator.md`:355–358).

Class 0 is the previous slot.

Class 1 is the other singles still timely for the source flag.

Class 2 is the rest with a target in the previous epoch, and class 3 is the rest. -/
def guideClass (state : BeaconState preset .pq) (single : SingleAttestationPq) : ℕ :=
  if state.slot.toNat = single.data.slot.toNat + 1 then 0
  else if timelyAt state single then 1
  else if computeEpochAtSlot preset single.data.slot < getCurrentEpoch state then 2 else 3

/-- The singles follow the guide's across-slot class order: classes never decrease along the list.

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

/-- Under the guide's order, the timely prefix is the list of all timely singles. -/
theorem timelySingles_eq_filter_of_guideOrdered (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    (ordered : GuideOrdered state singles) :
    timelySingles state singles = singles.filter (timelyAt state) := by
  induction singles with
  | nil => rfl
  | cons head tail more =>
    unfold GuideOrdered at ordered
    rw [List.pairwise_cons] at ordered
    unfold timelySingles at more ⊢
    by_cases headTimely : timelyAt state head = true
    · rw [List.takeWhile_cons_of_pos headTimely, List.filter_cons_of_pos headTimely,
        more ordered.2]
    · -- No timely single follows one that is not timely.
      rw [List.takeWhile_cons_of_neg headTimely, List.filter_cons_of_neg headTimely, eq_comm,
        List.filter_eq_nil_iff]
      intro single member timely
      have high : ¬ guideClass state head ≤ 1 :=
        fun le => headTimely ((timelyAt_iff_guideClass_le positive state head).mpr le)
      exact high (Nat.le_trans (ordered.1 single member)
        ((timelyAt_iff_guideClass_le positive state single).mp timely))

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

/-- From PQ, the block covers the timely singles of the input up to the signature budget.

The budget is the signature cap less the signatures of the block's attester slashings.

The input is any list; under `GuideOrdered` its timely prefix holds every timely single.

A prefix of the timely singles holds as many eligible pairs as the budget allows, up to all of them.

The block covers each eligible single of that prefix.

The timely slots are at most `integer_squareroot(SLOTS_PER_EPOCH)`, which must fit the cap.

Each single must be for a slot before the state's.

Singles of one slot must share data, as the votes of honest attesters do. -/
theorem computeBlockAttestations_covers_timely {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles attesterSlashings = .ok out)
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (sameData : SameDataAtRoot config checks state singles)
    (timelyFit : preset.SLOTS_PER_EPOCH.toNat.sqrt ≤ preset.MAX_ATTESTATIONS_PQ.toNat)
    (past : ∀ v ∈ singles, v.data.slot < state.slot)
    (oneData : ∀ a ∈ singles, ∀ b ∈ singles, a.data.slot = b.data.slot → a.data = b.data)
    -- The timely singles hold at most the orbit cap of orbit singles.
    (orbitFit : ((timelySingles state singles).filter (isOrbitSingle state)).length ≤
      preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    ∃ groups pre, CollectedGroups config checks state singles attesterSlashings groups out ∧
      pre <+: timelySingles state singles ∧
      min (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
            slashingSignatureCount attesterSlashings)
          (demandPairs config checks state (timelySingles state singles)).length ≤
        (demandPairs config checks state pre).length ∧
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        ∃ g ∈ groups, g.1 = v.data ∧ ∃ m ∈ g.2, m.attesterIndex = v.attesterIndex := by
  have fits := slashingSignatureCount_le_of_computeBlockAttestations computed
  set timely := timelySingles state singles with timelyEq
  obtain ⟨k, count⟩ := exists_take_demandPairs config checks state timely
    (Nat.min_le_right (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
        slashingSignatureCount attesterSlashings)
      (demandPairs config checks state timely).length)
  -- The input splits after the chosen prefix of its timely singles.
  have split :
      singles = timely.take k ++ (timely.drop k ++ singles.dropWhile (timelyAt state)) := by
    rw [← List.append_assoc, List.take_append_drop, timelyEq, timelySingles,
      List.takeWhile_append_dropWhile]
  have inTimely : ∀ v ∈ timely.take k, v ∈ timely := fun v h => List.mem_of_mem_take h
  have inSingles : ∀ v ∈ timely, v ∈ singles := fun v h => List.takeWhile_subset _ h
  rw [split] at computed sameData
  obtain ⟨groups, collected, covered⟩ := computeBlockAttestations_covers computed within nodup
    inRange room
    (by
      have least := Nat.min_le_left (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
        slashingSignatureCount attesterSlashings) (demandPairs config checks state timely).length
      rw [count]
      omega)
    ((roots_le_slots config checks state _ fun a ha b hb =>
      oneData a (inSingles a (inTimely a ha)) b (inSingles b (inTimely b hb))).trans
      ((slots_le_sqrt state _
        (fun v h => List.mem_takeWhile_imp (inTimely v h))
        (fun v h => past v (inSingles v (inTimely v h)))).trans timelyFit))
    (((List.take_sublist k timely).filter _).length_le.trans orbitFit)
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
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles attesterSlashings = .ok out)
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (timelyFit : preset.SLOTS_PER_EPOCH.toNat.sqrt ≤ preset.MAX_ATTESTATIONS_PQ.toNat)
    (past : ∀ v ∈ singles, v.data.slot < state.slot)
    (oneData : ∀ a ∈ singles, ∀ b ∈ singles, a.data.slot = b.data.slot → a.data = b.data)
    -- The timely singles hold at most the orbit cap of orbit singles.
    (orbitFit : ((timelySingles state singles).filter (isOrbitSingle state)).length ≤
      preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    (∃ groups pre, CollectedGroups config checks state singles attesterSlashings groups out ∧
      pre <+: timelySingles state singles ∧
      min (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
            slashingSignatureCount attesterSlashings)
          (demandPairs config checks state (timelySingles state singles)).length ≤
        (demandPairs config checks state pre).length ∧
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        ∃ g ∈ groups, g.1 = v.data ∧ ∃ m ∈ g.2, m.attesterIndex = v.attesterIndex) ∨
      ∃ a ∈ singles, ∃ b ∈ singles, a.data ≠ b.data ∧
        ∃ r : Root, SszType.hashTreeRoot a.data = .ok r ∧ SszType.hashTreeRoot b.data = .ok r :=
  (sameDataAtRoot_or_collision config checks state singles).imp
    (fun sameData => computeBlockAttestations_covers_timely computed within nodup inRange room
      sameData
      timelyFit past oneData orbitFit) id

/-- From PQ, `processBlock` flags the covered timely prefix of class-ordered singles, or collides.

The prefix holds at least min(signature cap, eligible timely (data root, attester) pairs) pairs.

Each eligible single of it with a matching target root has its flag; the count is of pairs.

The gap before the block may be of any length; only the source-timely singles are covered.

The other premises are those of `processBlock_honestBlock_collected`, read on the singles. -/
theorem processBlock_honestBlock_gathersTimely [LawfulSszType (BeaconBlockBody preset .pq)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {config : Config} {budget scoreBound scale : Nat}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {state : BeaconState preset .pq} {proposerKey : Signatures.SecretKey}
    {block : BeaconBlock preset .pq} {engine : ExecutionEngine preset .pq}
    (honestBlock : HonestBlock config state proposerKey block)
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.pubkey = Signatures.skToPk proposerKey ∧ validator.slashed = false)
    (fresh : state.latestBlockHeader.slot < state.slot)
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (scores : InactivityScoresMatch state)
    (sized : SszType.Sized block.body)
    (withdraws : ∀ parented headed : BeaconState preset .pq,
      processParentExecutionPayload config .bls state (by decide) block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (by decide) (fun before => absurd before (by decide)) =
          .ok withdrawn)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (holds : WithinBudget budget scoreBound state)
    (participation : ParticipationMatches state)
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments (by decide)).elements.toList,
      payment.weight.toNat + budget < 2 ^ 64)
    (pqRoom : BaseRewardRoom state)
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (signatureBudget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- The attesting sets are well formed, the recent ones are held and meet the orbit scaling.
    (sets : AttestingSetsWellFormed state) (held : AttestingSetHeld state (getCurrentEpoch state))
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    (fitPrevious : OrbitScaleFitAt state (by decide) (getPreviousEpoch state) scale)
    (fitCurrent : OrbitScaleFitAt state (by decide) (getCurrentEpoch state) scale)
    (wide : preset.baseRewardCeiling * 2 ^ 26 < 2 ^ 64)
    (committeeRoom : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (timelyFit : preset.SLOTS_PER_EPOCH.toNat.sqrt ≤ preset.MAX_ATTESTATIONS_PQ.toNat)
    -- The budget has room for the rewards of a block of the most signatures.
    (room : budget + preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
      (64 * (preset.baseRewardCeiling * max 1 scale)) / 448 +
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
          (64 * (preset.baseRewardCeiling * max 1 scale)) < 2 ^ 64)
    {singles : List SingleAttestationPq}
    -- The block carries the collector's attestations of the singles, given in the guide's order.
    --
    -- An honest block carries no attester slashing, so the collector takes none.
    (carried :
      computeBlockAttestations config .bls state singles [] = .ok block.body.attestations.data)
    (ordered : GuideOrdered state singles)
    (oneData : ∀ a ∈ singles, ∀ b ∈ singles, a.data.slot = b.data.slot → a.data = b.data)
    (recent : ∀ v ∈ singles, v.data.target.epoch = getPreviousEpoch state ∨
      v.data.target.epoch = getCurrentEpoch state)
    (slotEpoch : ∀ v ∈ singles, v.data.target.epoch = computeEpochAtSlot preset v.data.slot)
    (past : ∀ v ∈ singles, v.data.slot < state.slot)
    (early : ∀ v ∈ singles,
      v.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (source : ∀ v ∈ singles, v.data.source =
      if v.data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    (indexed : ∀ v ∈ singles, v.data.index < 2 ∧
      (isAttestationSameSlot state v.data = .ok true → v.data.index = 0))
    -- The source-timely singles hold at most the orbit cap of orbit singles.
    (orbitFit : ((singles.filter (timelyAt state)).filter (isOrbitSingle state)).length ≤
      preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    (∃ after, processBlock config .bls engine state block = .ok after ∧
      ∃ pre, pre <+: singles.filter (timelyAt state) ∧
        min preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
            (demandPairs config .bls state (singles.filter (timelyAt state))).length ≤
          (demandPairs config .bls state pre).length ∧
        ∀ v ∈ pre, ∀ r, collectCheck config .bls state v = .ok (some r) →
          getBlockRoot state v.data.target.epoch = .ok v.data.target.root →
          TargetFlagAt (recentParticipation after (by decide)
            (v.data.target.epoch == getCurrentEpoch state)) v.attesterIndex.toNat) ∨
      ∃ a ∈ singles, ∃ b ∈ singles, a.data ≠ b.data ∧
        ∃ r : Root, SszType.hashTreeRoot a.data = .ok r ∧ SszType.hashTreeRoot b.data = .ok r := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  rw [← timelySingles_eq_filter_of_guideOrdered positive ordered]
  refine (computeBlockAttestations_covers_timely_or_collision carried holds.within sets.nodup
    sets.inRange committeeRoom timelyFit past oneData
    (by rwa [timelySingles_eq_filter_of_guideOrdered positive ordered])).imp ?_ id
  rintro ⟨groups, pre, collected, isPrefix, count, covered⟩
  -- Each group holds the data of a single of the input.
  have groupData : ∀ g ∈ groups, ∃ m ∈ singles, m.data = g.1 := by
    intro g gIn
    obtain ⟨a, -, group⟩ := exists_mem_of_forall₂ collected.2.2.1 gIn
    obtain ⟨-, nonempty, -, members, -⟩ := group
    obtain ⟨m, mIn⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨mInput, mData, -⟩ := members m mIn
    exact ⟨m, mInput, mData⟩
  -- The groups hold at most the signature cap of members.
  have signers := Nat.mul_le_mul_right (64 * (preset.baseRewardCeiling * max 1 scale))
    (Nat.le_of_add_right_le collected.2.1)
  have shares := Nat.div_le_div_right (c := 448) signers
  obtain ⟨after, processed, flagged⟩ := processBlock_honestBlock_collected apart honestBlock
    owned fresh inTree periodFits scores sized withdraws roots gloasRoots slotRoom increment
    scaled incrementLe holds participation paymentRoom pqRoom positions signatureBudget collected
    sets held previousHeld fitPrevious fitCurrent wide (by omega)
    (fun g gIn => by obtain ⟨m, mIn, eq⟩ := groupData g gIn; rw [← eq]; exact recent m mIn)
    (fun g gIn => by obtain ⟨m, mIn, eq⟩ := groupData g gIn; rw [← eq]; exact slotEpoch m mIn)
    (fun g gIn => by
      obtain ⟨m, mIn, eq⟩ := groupData g gIn
      rw [← eq]
      exact UInt64.lt_iff_toNat_lt.mp (past m mIn))
    (fun g gIn => by obtain ⟨m, mIn, eq⟩ := groupData g gIn; rw [← eq]; exact early m mIn)
    (fun g gIn => by obtain ⟨m, mIn, eq⟩ := groupData g gIn; rw [← eq]; exact source m mIn)
    (fun g gIn => by obtain ⟨m, mIn, eq⟩ := groupData g gIn; rw [← eq]; exact indexed m mIn)
  refine ⟨after, processed, pre, isPrefix, count, fun v vIn r eligible target => ?_⟩
  -- The group that covers the single holds a member with its attester and its data.
  obtain ⟨g, gIn, gData, m, mIn, mIndex⟩ := covered v vIn r eligible
  have flag := flagged g gIn (by rw [gData]; exact target) m mIn
  rw [mIndex, gData] at flag
  exact flag

end EthLib.Consensus
