module

public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.PqGroupCount
public import EthLib.Base.Proofs.MapM
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Forall2

/-!
# Proofs: the PQ attestations of an honest block

From PQ an honest proposer collects single attestations into groups, one group for each root of
attestation data, with the routine `computeBlockAttestations`.

It skips a single that fails a check, one whose attester its group already has, and a new root
once the groups reach `MAX_ATTESTATIONS_ELECTRA`. It stops once it holds
`MAX_ATTESTATION_SIGNATURES_PER_BLOCK` signatures.

This file proves three facts about a successful run.

* `computeBlockAttestations_groups`: each emitted attestation is the group of its ordered
  members, with their committees, distinct seats, bits and signatures.
* `computeBlockAttestations_covers`: each eligible single of a prefix is covered, when the
  eligible pairs of that prefix fit both caps.
* `computeBlockAttestations_ok`: the run succeeds when every check reads, the data of one root
  agree, and the signature cap fits an attestation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset}

/-- A group of the collector: the root of its data, its data and its members, newest first. -/
abbrev CollectorGroup := Root × AttestationData × List SingleAttestationPq

/-- The checks of the collector on one single attestation, in its order, without its two caps.

It gives the root of the data of an eligible single, and nothing for a single the collector
skips. It fails when a read on the branch of the single fails. -/
def collectCheck (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (s : SingleAttestationPq) : Except ProposerError (Option Root) := do
  let epoch := computeEpochAtSlot preset s.data.slot
  if s.committeeIndex ≥ getCommitteeCountPerSlot state epoch then return none
  let committee ← (getBeaconCommittee state s.data.slot s.committeeIndex).mapError .accessor
  if !committee.contains s.attesterIndex then return none
  let domain ← (getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch)).mapError
    .accessor
  let root ← (computeSigningRoot s.data domain).mapError .ssz
  if !checks.xmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex)
      root s.signature then return none
  let dataRoot ← (SszType.hashTreeRoot s.data).mapError .ssz
  return some dataRoot

/-- The eligible pairs of data root and attester of a list, each once. -/
def demandPairs (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (singles : List SingleAttestationPq) : List (Root × ValidatorIndex) :=
  (singles.filterMap fun s => match collectCheck config checks state s with
    | .ok (some r) => some (r, s.attesterIndex)
    | _ => none).dedup

/-- Eligible singles of a list with one data root have one data. -/
def SameDataAtRoot (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (singles : List SingleAttestationPq) : Prop :=
  ∀ a ∈ singles, ∀ b ∈ singles, ∀ r, collectCheck config checks state a = .ok (some r) →
    collectCheck config checks state b = .ok (some r) → a.data = b.data

/-- The seats of a group: its committees, in emitted order, concatenated. -/
def groupSeats (committees : List (Array ValidatorIndex)) : List ValidatorIndex :=
  committees.flatMap Array.toList

/-- One emitted attestation and the ordered members of its group.

The data is the data that the group keeps. The committees are those that the emission reads,
in its order. The bits mark the seats of the members. -/
def CollectedGroup (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (singles : List SingleAttestationPq)
    (data : AttestationData) (members : List SingleAttestationPq)
    (attestation : Attestation preset .pq) : Prop :=
  attestation.data = data ∧ members ≠ [] ∧
  (members.map (·.attesterIndex)).Nodup ∧
  -- Every member is an eligible single of the input, with the data of the group.
  (∀ m ∈ members, m ∈ singles ∧ m.data = data ∧
    ∃ r, collectCheck config checks state m = .ok (some r)) ∧
  ∃ committees : List (Array ValidatorIndex),
    List.Forall₂ (fun i c => getBeaconCommittee state data.slot i = .ok c)
      (sortedSet (members.map (·.committeeIndex))) committees ∧
    (groupSeats committees).Nodup ∧
    (∀ m ∈ members, m.attesterIndex ∈ groupSeats committees) ∧
    attestation.aggregationBits.bits =
      (groupSeats committees).toArray.map
        (fun v => members.any (fun m => m.attesterIndex == v)) ∧
    (attestation.committeeBits (by decide)).bits = Vector.ofFn (fun i =>
      (sortedSet (members.map (·.committeeIndex))).contains i.val.toUInt64) ∧
    (attestation.signature.xmss (Nat.le_refl _)).data =
      ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).flatMap
        (fun m => m.signature.toList)).toArray

/-- All emitted groups, in output order, within both caps of the collector. -/
def CollectedGroups (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (singles : List SingleAttestationPq)
    (groups : List (AttestationData × List SingleAttestationPq))
    (out : Array (Attestation preset .pq)) : Prop :=
  groups.length ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat ∧
  (groups.map (·.2.length)).sum ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ∧
  List.Forall₂ (fun g a => CollectedGroup config checks state singles g.1 g.2 a) groups out.toList

/-! ## The loop of the collector -/

/-- One step of the loop of the collector, as the routine elaborates it. -/
def collectBody (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (s : SingleAttestationPq) (acc : Array CollectorGroup × Nat) :
    Except ProposerError (ForInStep (Array CollectorGroup × Nat)) :=
  let groups := acc.fst
  let count := acc.snd
  if count == preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat then pure (.done (groups, count))
  else
    let epoch := computeEpochAtSlot preset s.data.slot
    if s.committeeIndex ≥ getCommitteeCountPerSlot state epoch then pure (.yield (groups, count))
    else do
      let committee ← Except.mapError ProposerError.accessor
        (getBeaconCommittee state s.data.slot s.committeeIndex)
      if !committee.contains s.attesterIndex then pure (.yield (groups, count))
      else do
        let domain ← Except.mapError ProposerError.accessor
          (getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch))
        let root ← Except.mapError ProposerError.ssz (computeSigningRoot s.data domain)
        if !checks.xmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex)
            root s.signature then pure (.yield (groups, count))
        else do
          let dataRoot ← Except.mapError ProposerError.ssz (SszType.hashTreeRoot s.data)
          let jp : Unit → Array CollectorGroup →
              Except ProposerError (ForInStep (Array CollectorGroup × Nat)) :=
            fun _ groups => pure (.yield (groups, count + 1))
          match groups.findFinIdx? (fun g => g.fst == dataRoot) with
          | some i =>
            match groups[i] with
            | (key, data, members) =>
              if members.any (fun m => m.attesterIndex == s.attesterIndex) then
                pure (.yield (groups, count))
              else jp () (groups.set i (key, data, s :: members))
          | _ =>
            if groups.size == preset.MAX_ATTESTATIONS_ELECTRA.toNat then
              pure (.yield (groups, count))
            else jp () (groups.push (dataRoot, s.data, [s]))

/-- The admission of an eligible single with data root `r`, after the checks and the stop. -/
def collectAdmit (groups : Array CollectorGroup) (count : Nat) (s : SingleAttestationPq)
    (r : Root) : Array CollectorGroup × Nat :=
  match groups.findFinIdx? (fun g => g.fst == r) with
  | some i =>
    match groups[i] with
    | (key, data, members) =>
      if members.any (fun m => m.attesterIndex == s.attesterIndex) then (groups, count)
      else (groups.set i (key, data, s :: members), count + 1)
  | _ =>
    if groups.size == preset.MAX_ATTESTATIONS_ELECTRA.toNat then (groups, count)
    else (groups.push (r, s.data, [s]), count + 1)

/-- A step of the loop stops at the signature cap, skips a single that is not eligible, or
admits an eligible one. -/
theorem collectBody_ok {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq} {groups : Array CollectorGroup}
    {count : Nat} {step : ForInStep (Array CollectorGroup × Nat)}
    (stepped : collectBody config checks state s (groups, count) = .ok step) :
    (count = preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ∧ step = .done (groups, count)) ∨
    (count ≠ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ∧
      collectCheck config checks state s = .ok none ∧ step = .yield (groups, count)) ∨
    (count ≠ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ∧
      ∃ r, collectCheck config checks state s = .ok (some r) ∧
        step = .yield (collectAdmit (preset := preset) groups count s r)) := by
  unfold collectBody at stepped
  by_cases full : count = preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
  · left
    simp only [full, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped
    exact ⟨full, by rw [← stepped, full]⟩
  right
  have notFull : (count == preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) = false := by
    simpa using full
  simp only [notFull, Bool.false_eq_true, ↓reduceIte] at stepped
  unfold collectCheck
  by_cases outside : s.committeeIndex ≥ getCommitteeCountPerSlot state
      (computeEpochAtSlot preset s.data.slot)
  · simp only [outside, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped ⊢
    exact .inl ⟨full, trivial, stepped.symm⟩
  simp only [outside, ↓reduceIte] at stepped ⊢
  cases committeeOk : getBeaconCommittee state s.data.slot s.committeeIndex with
  | error e => simp [committeeOk, bind, Except.bind, Except.mapError] at stepped
  | ok committee =>
  simp only [committeeOk, Except.mapError, bind, Except.bind] at stepped ⊢
  by_cases absent : (!committee.contains s.attesterIndex) = true
  · simp only [absent, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped ⊢
    exact .inl ⟨full, trivial, stepped.symm⟩
  simp only [absent, Bool.false_eq_true, ↓reduceIte] at stepped ⊢
  cases domainOk : getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) with
  | error e => simp [domainOk] at stepped
  | ok domain =>
  simp only [domainOk] at stepped ⊢
  cases rootOk : computeSigningRoot s.data domain with
  | error e => simp [rootOk] at stepped
  | ok root =>
  simp only [rootOk] at stepped ⊢
  by_cases bad : (!checks.xmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex)
      root s.signature) = true
  · simp only [bad, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped ⊢
    exact .inl ⟨full, trivial, stepped.symm⟩
  simp only [bad, Bool.false_eq_true, ↓reduceIte] at stepped ⊢
  cases dataRootOk : SszType.hashTreeRoot s.data with
  | error e => simp [dataRootOk] at stepped
  | ok dataRoot =>
  simp only [dataRootOk, pure, Except.pure] at stepped ⊢
  refine .inr ⟨full, dataRoot, rfl, ?_⟩
  unfold collectAdmit
  cases found : groups.findFinIdx? (fun g => g.fst == dataRoot) with
  | none =>
    simp only [found] at stepped ⊢
    split at stepped <;> simp_all
  | some i =>
    simp only [found] at stepped ⊢
    by_cases dup : ∃ x ∈ groups[i].2.2, x.attesterIndex = s.attesterIndex
    · simp_all
    · have fresh : (groups[i].2.2.any fun m => m.attesterIndex == s.attesterIndex) = false := by
        simpa using dup
      simp only [fresh, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at stepped ⊢
      exact stepped.symm

/-! ## The invariant of the loop -/

/-- The pairs of data root and attester that the groups hold. -/
def admittedPairs (groups : List CollectorGroup) : List (Root × ValidatorIndex) :=
  groups.flatMap fun g => g.2.2.map fun m => (g.1, m.attesterIndex)

/-- A shorter list without repeats inside a longer one, missing one of its entries. -/
private theorem length_lt_of_subset {α : Type} [DecidableEq α] {small large : List α}
    (smallNodup : small.Nodup) (largeNodup : large.Nodup) (sub : small ⊆ large) {a : α}
    (mem : a ∈ large) (missing : a ∉ small) : small.length < large.length := by
  rw [← List.toFinset_card_of_nodup smallNodup, ← List.toFinset_card_of_nodup largeNodup]
  have subset : small.toFinset ⊆ large.toFinset := fun x hx =>
    List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hx))
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset subset).mpr
    ⟨a, List.mem_toFinset.mpr mem, fun h => missing (List.mem_toFinset.mp h)⟩)

/-- A list without repeats inside another list without repeats is no longer. -/
private theorem length_le_of_subset {α : Type} [DecidableEq α] {small large : List α}
    (smallNodup : small.Nodup) (largeNodup : large.Nodup) (sub : small ⊆ large) :
    small.length ≤ large.length := by
  rw [← List.toFinset_card_of_nodup smallNodup, ← List.toFinset_card_of_nodup largeNodup]
  exact Finset.card_le_card fun x hx => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hx))

/-- A pair of the demand of a list comes from an eligible single of that list. -/
theorem mem_demandPairs {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {p : Root × ValidatorIndex} :
    p ∈ demandPairs config checks state singles ↔
      ∃ s ∈ singles, collectCheck config checks state s = .ok (some p.1) ∧
        s.attesterIndex = p.2 := by
  unfold demandPairs
  rw [List.mem_dedup, List.mem_filterMap]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  cases h : collectCheck config checks state s with
  | error e => simp
  | ok r =>
    cases r with
    | none => simp
    | some r =>
      obtain ⟨root, index⟩ := p
      simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq]

/-- What a loop holds after reading the singles `read`, in groups `groups` and count `count`. -/
structure CollectInv (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (read : List SingleAttestationPq)
    (groups : Array CollectorGroup) (count : Nat) : Prop where
  /-- No two groups have one root. -/
  roots : (groups.toList.map (·.1)).Nodup
  /-- No pair of root and attester is held twice. -/
  pairs : (admittedPairs groups.toList).Nodup
  /-- The count is the number of pairs held. -/
  counted : (admittedPairs groups.toList).length = count
  /-- The count stays within the signature cap. -/
  capped : count ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
  /-- The groups stay within the group cap. -/
  sized : groups.size ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat
  /-- A group has a member, one with its data, and only eligible read singles of its root. -/
  group : ∀ g ∈ groups.toList, g.2.2 ≠ [] ∧ (∃ m ∈ g.2.2, m.data = g.2.1) ∧
    ∀ m ∈ g.2.2, m ∈ read ∧ collectCheck config checks state m = .ok (some g.1)

/-- The loop starts with no group. -/
theorem CollectInv.start {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} :
    CollectInv config checks state [] #[] 0 where
  roots := List.nodup_nil
  pairs := List.nodup_nil
  counted := rfl
  capped := Nat.zero_le _
  sized := Nat.zero_le _
  group := by simp

/-- Reading one more single keeps the invariant when the groups stay. -/
theorem CollectInv.extend {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat} (inv : CollectInv config checks state read
      groups count) (x : SingleAttestationPq) :
    CollectInv config checks state (read ++ [x]) groups count :=
  { inv with
    group := fun g mem => by
      obtain ⟨nonempty, witness, members⟩ := inv.group g mem
      exact ⟨nonempty, witness, fun m mm =>
        ⟨List.mem_append_left _ (members m mm).1, (members m mm).2⟩⟩ }

/-- The pairs held come from eligible read singles. -/
theorem CollectInv.admitted_subset {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (inv : CollectInv config checks state read groups count) :
    admittedPairs groups.toList ⊆ demandPairs config checks state read := by
  intro p mem
  simp only [admittedPairs, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨g, gMem, m, mMem, rfl⟩ := mem
  obtain ⟨-, -, members⟩ := inv.group g gMem
  exact mem_demandPairs.mpr ⟨m, (members m mMem).1, (members m mMem).2, rfl⟩

/-- The roots of the groups are roots of the demand of the read singles. -/
theorem CollectInv.roots_subset {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (inv : CollectInv config checks state read groups count) :
    groups.toList.map (·.1) ⊆ ((demandPairs config checks state read).map (·.1)).dedup := by
  intro r mem
  obtain ⟨g, gMem, rfl⟩ := List.mem_map.mp mem
  obtain ⟨nonempty, -, members⟩ := inv.group g gMem
  obtain ⟨m, mMem⟩ := List.exists_mem_of_ne_nil _ nonempty
  rw [List.mem_dedup, List.mem_map]
  exact ⟨(g.1, m.attesterIndex),
    mem_demandPairs.mpr ⟨m, (members m mMem).1, (members m mMem).2, rfl⟩, rfl⟩

/-- Adding a member to group `i` adds its pair to the pairs held. -/
private theorem admittedPairs_set_perm {l : List CollectorGroup} {i : Nat} (hi : i < l.length)
    (x : SingleAttestationPq) :
    (admittedPairs (l.set i (l[i].1, l[i].2.1, x :: l[i].2.2))).Perm
      ((l[i].1, x.attesterIndex) :: admittedPairs l) := by
  have split : admittedPairs l = admittedPairs (l.take i) ++
      (l[i].2.2.map fun m => (l[i].1, m.attesterIndex)) ++ admittedPairs (l.drop (i + 1)) := by
    have whole := List.take_append_drop i l
    rw [← List.getElem_cons_drop hi] at whole
    conv_lhs => rw [← whole]
    simp only [admittedPairs, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [split, List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hi)]
  simp only [admittedPairs, List.flatMap_append, List.flatMap_cons, List.map_cons,
    List.cons_append, List.append_assoc]
  exact List.perm_middle

/-- An admission keeps the invariant, keeps the pairs held, and holds the pair of the single
unless the group cap rejects a new root. -/
theorem CollectInv.admit {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (inv : CollectInv config checks state read groups count)
    (notFull : count ≠ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    {x : SingleAttestationPq} {r : Root}
    (eligible : collectCheck config checks state x = .ok (some r)) :
    CollectInv config checks state (read ++ [x])
      (collectAdmit (preset := preset) groups count x r).1
      (collectAdmit (preset := preset) groups count x r).2 ∧
    admittedPairs groups.toList ⊆
      admittedPairs (collectAdmit (preset := preset) groups count x r).1.toList ∧
    ((r, x.attesterIndex) ∈
        admittedPairs (collectAdmit (preset := preset) groups count x r).1.toList ∨
      groups.size = preset.MAX_ATTESTATIONS_ELECTRA.toNat ∧ r ∉ groups.toList.map (·.1)) := by
  unfold collectAdmit
  cases found : groups.findFinIdx? (fun g => g.fst == r) with
  | some i =>
    have key : groups[i].1 = r := by
      simpa using (Array.findFinIdx?_eq_some_iff.mp found).1
    subst key
    have iLt : i.val < groups.toList.length := by simp
    have atI : groups.toList[i.val] = groups[i] := by simp
    have gMem : groups[i] ∈ groups.toList := by simp
    by_cases dup : (groups[i].2.2.any fun m => m.attesterIndex == x.attesterIndex) = true
    · simp only [dup, ↓reduceIte]
      refine ⟨inv.extend x, fun _ h => h, .inl ?_⟩
      obtain ⟨m, mMem, same⟩ := List.any_eq_true.mp dup
      simp only [admittedPairs, List.mem_flatMap, List.mem_map]
      exact ⟨groups[i], gMem, m, mMem, by rw [(beq_iff_eq.mp same)]⟩
    simp only [dup, Bool.false_eq_true, ↓reduceIte]
    have perm := admittedPairs_set_perm iLt x
    rw [atI] at perm
    simp only [Array.toList_set]
    -- The pair of the single is new: the only group with its root is group `i`.
    have fresh : (groups[i].1, x.attesterIndex) ∉ admittedPairs groups.toList := by
      intro mem
      simp only [admittedPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at mem
      obtain ⟨g, gIn, m, mIn, sameRoot, sameIndex⟩ := mem
      have same : g = groups[i] := List.inj_on_of_nodup_map inv.roots gIn gMem sameRoot
      subst same
      exact dup (List.any_eq_true.mpr ⟨m, mIn, by simp [sameIndex]⟩)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun p mem => perm.mem_iff.mpr (.tail _ mem),
      .inl (perm.mem_iff.mpr (.head _))⟩
    · simp only [Array.toList_set]
      rw [List.map_set]
      have keep : (groups.toList.map (·.1)).set i.val groups[i].1 = groups.toList.map (·.1) := by
        conv_rhs => rw [← List.set_getElem_self (as := groups.toList.map (·.1))
          (i := i.val) (by simp)]
        simp
      rw [keep]
      exact inv.roots
    · simp only [Array.toList_set]
      exact perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh, inv.pairs⟩)
    · simp only [Array.toList_set]
      rw [perm.length_eq, List.length_cons, inv.counted]
    · exact Nat.lt_of_le_of_ne inv.capped notFull
    · simpa using inv.sized
    · intro g mem
      simp only [Array.toList_set] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · obtain ⟨nonempty, witness, members⟩ := inv.group g old
        exact ⟨nonempty, witness, fun m mm =>
          ⟨List.mem_append_left _ (members m mm).1, (members m mm).2⟩⟩
      · obtain ⟨-, ⟨w, wMem, wData⟩, members⟩ := inv.group groups[i] gMem
        refine ⟨List.cons_ne_nil _ _, ⟨w, List.mem_cons_of_mem _ wMem, wData⟩, fun m mm => ?_⟩
        rcases List.mem_cons.mp mm with rfl | old
        · exact ⟨List.mem_append_right _ (List.mem_singleton_self _), eligible⟩
        · exact ⟨List.mem_append_left _ (members m old).1, (members m old).2⟩
  | none =>
    have noRoot : r ∉ groups.toList.map (·.1) := by
      intro mem
      obtain ⟨g, gIn, same⟩ := List.mem_map.mp mem
      exact Array.findFinIdx?_eq_none_iff.mp found g (Array.mem_toList_iff.mp gIn)
        (beq_iff_eq.mpr same)
    by_cases capped : groups.size = preset.MAX_ATTESTATIONS_ELECTRA.toNat
    · simp only [capped, beq_self_eq_true, ↓reduceIte]
      exact ⟨inv.extend x, fun _ h => h, .inr ⟨trivial, noRoot⟩⟩
    have notCapped : (groups.size == preset.MAX_ATTESTATIONS_ELECTRA.toNat) = false := by
      simpa using capped
    simp only [notCapped, Bool.false_eq_true, ↓reduceIte]
    have pushed : admittedPairs (groups.push (r, x.data, [x])).toList =
        admittedPairs groups.toList ++ [(r, x.attesterIndex)] := by
      simp [admittedPairs, Array.toList_push, List.flatMap_append]
    have fresh : (r, x.attesterIndex) ∉ admittedPairs groups.toList := by
      intro mem
      simp only [admittedPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at mem
      obtain ⟨g, gIn, m, -, sameRoot, -⟩ := mem
      exact noRoot (List.mem_map.mpr ⟨g, gIn, sameRoot⟩)
    rw [pushed]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun p mem => List.mem_append_left _ mem,
      .inl (List.mem_append_right _ (List.mem_singleton_self _))⟩
    · rw [Array.toList_push, List.map_append, List.nodup_append]
      exact ⟨inv.roots, List.nodup_singleton _, fun a aIn b bIn same => by
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at bIn
        exact noRoot (bIn ▸ same ▸ aIn)⟩
    · rw [pushed, List.nodup_append]
      exact ⟨inv.pairs, List.nodup_singleton _, fun a aIn b bIn same => by
        rw [List.mem_singleton] at bIn
        exact fresh (bIn ▸ same ▸ aIn)⟩
    · rw [pushed, List.length_append, inv.counted]
      rfl
    · exact Nat.lt_of_le_of_ne inv.capped notFull
    · rw [Array.size_push]
      exact Nat.lt_of_le_of_ne inv.sized capped
    · intro g mem
      rw [Array.toList_push] at mem
      rcases List.mem_append.mp mem with old | new
      · obtain ⟨nonempty, witness, members⟩ := inv.group g old
        exact ⟨nonempty, witness, fun m mm =>
          ⟨List.mem_append_left _ (members m mm).1, (members m mm).2⟩⟩
      · rw [List.mem_singleton] at new
        subst new
        refine ⟨List.cons_ne_nil _ _, ⟨x, List.mem_singleton_self _, rfl⟩, fun m mm => ?_⟩
        rw [List.mem_singleton] at mm
        subst mm
        exact ⟨List.mem_append_right _ (List.mem_singleton_self _), eligible⟩

/-- The demand of a prefix lies in the demand of the whole list. -/
theorem demandPairs_subset_of_prefix {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {read pre : List SingleAttestationPq} (within : read <+: pre) :
    demandPairs config checks state read ⊆ demandPairs config checks state pre := by
  intro p mem
  obtain ⟨s, sIn, ok, same⟩ := mem_demandPairs.mp mem
  exact mem_demandPairs.mpr ⟨s, within.subset sIn, ok, same⟩

/-- The coverage that the loop holds of a prefix `pre`, after reading `read`.

While it reads inside `pre`, it covers the singles read; past `pre`, every single of `pre`. -/
def CollectCov (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (pre read : List SingleAttestationPq) (groups : Array CollectorGroup) : Prop :=
  ∀ v, (v ∈ read ∧ read <+: pre ∨ v ∈ pre ∧ pre <+: read) →
    ∀ r, collectCheck config checks state v = .ok (some r) →
      (r, v.attesterIndex) ∈ admittedPairs groups.toList

/-- Coverage carries to one more single, when the pairs held grow and that single, if eligible
and inside `pre`, is held. -/
private theorem CollectCov.step {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {pre read : List SingleAttestationPq}
    {groups groups' : Array CollectorGroup} {x : SingleAttestationPq}
    (cov : CollectCov config checks state pre read groups)
    (grows : admittedPairs groups.toList ⊆ admittedPairs groups'.toList)
    (held : read ++ [x] <+: pre → ∀ r, collectCheck config checks state x = .ok (some r) →
      (r, x.attesterIndex) ∈ admittedPairs groups'.toList) :
    CollectCov config checks state pre (read ++ [x]) groups' := by
  -- A single of `read ++ [x]`, while that list is a prefix of `pre`.
  have inside : ∀ v ∈ read ++ [x], read ++ [x] <+: pre → ∀ r,
      collectCheck config checks state v = .ok (some r) →
        (r, v.attesterIndex) ∈ admittedPairs groups'.toList := by
    intro v vIn within r ok
    rcases List.mem_append.mp vIn with old | new
    · exact grows (cov v (.inl ⟨old, (List.prefix_append read [x]).trans within⟩) r ok)
    · rw [List.mem_singleton] at new
      subst new
      exact held within r ok
  rintro v (⟨vIn, within⟩ | ⟨vIn, past⟩) r ok
  · exact inside v vIn within r ok
  · rcases List.prefix_concat_iff.mp past with same | earlier
    · exact inside v (same ▸ vIn) (same ▸ List.prefix_refl _) r ok
    · exact grows (cov v (.inr ⟨vIn, earlier⟩) r ok)

/-- A successful loop ends in groups that keep the invariant over some prefix of the input.

When the eligible pairs of a prefix `pre` fit both caps, the groups hold the pair of every
eligible single of `pre`. -/
theorem collect_loop {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {pre suf : List SingleAttestationPq}
    {out : Array CollectorGroup × Nat}
    (looped : forIn (pre ++ suf) ((#[] : Array CollectorGroup), 0)
      (collectBody config checks state) = .ok out)
    (signatures : (demandPairs config checks state pre).length ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (groupLimit : ((demandPairs config checks state pre).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_ELECTRA.toNat) :
    (∃ read, read <+: pre ++ suf ∧ CollectInv config checks state read out.1 out.2) ∧
    ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
      (r, v.attesterIndex) ∈ admittedPairs out.1.toList := by
  -- The coverage of every single of `pre` when the signature cap stops the loop.
  have atStop : ∀ read groups count, read <+: pre ++ suf →
      CollectInv config checks state read groups count →
      CollectCov config checks state pre read groups →
      count = preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat →
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        (r, v.attesterIndex) ∈ admittedPairs groups.toList := by
    intro read groups count readPrefix inv cov full v vIn r ok
    rcases List.prefix_or_prefix_of_prefix readPrefix (List.prefix_append pre suf) with
      within | past
    · by_contra missing
      have lt := length_lt_of_subset inv.pairs (List.nodup_dedup _)
        (fun p h => demandPairs_subset_of_prefix within (inv.admitted_subset h))
        (mem_demandPairs.mpr ⟨v, vIn, ok, rfl⟩) missing
      rw [inv.counted, full] at lt
      exact absurd signatures (Nat.not_le_of_lt lt)
    · exact cov v (.inr ⟨vIn, past⟩) r ok
  have start : CollectCov config checks state pre [] (#[] : Array CollectorGroup) := by
    rintro v (⟨vIn, -⟩ | ⟨vIn, past⟩) r ok
    · cases vIn
    · rw [List.prefix_nil.mp past] at vIn
      cases vIn
  refine forIn_ok_invariant
    (fun read st => read <+: pre ++ suf ∧ CollectInv config checks state read st.1 st.2 ∧
      CollectCov config checks state pre read st.1)
    (fun st => (∃ read, read <+: pre ++ suf ∧ CollectInv config checks state read st.1 st.2) ∧
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        (r, v.attesterIndex) ∈ admittedPairs st.1.toList)
    ⟨List.nil_prefix, CollectInv.start, start⟩ ?_ ?_ ?_ looped
  · rintro read x rest st st' split ⟨-, inv, cov⟩ stepped
    obtain ⟨groups, count⟩ := st
    have readPrefix : read ++ [x] <+: pre ++ suf := ⟨rest, by rw [split]; simp⟩
    rcases collectBody_ok stepped with ⟨-, stop⟩ | ⟨-, skipped, ⟨⟩⟩ | ⟨notFull, r, ok, ⟨⟩⟩
    · cases stop
    · refine ⟨readPrefix, inv.extend x, cov.step (fun _ h => h) fun _ r' ok' => ?_⟩
      rw [skipped] at ok'
      cases ok'
    · obtain ⟨inv', grows, admitted⟩ := inv.admit notFull ok
      refine ⟨readPrefix, inv', cov.step grows fun within r' ok' => ?_⟩
      rw [ok] at ok'
      cases ok'
      rcases admitted with held | ⟨capped, noRoot⟩
      · exact held
      -- The group cap rejects only a root beyond the roots of `pre`.
      exfalso
      have lt := length_lt_of_subset inv.roots (List.nodup_dedup _)
        (fun a mem' => by
          have mem := inv.roots_subset mem'
          rw [List.mem_dedup] at mem ⊢
          obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp mem
          exact List.mem_map.mpr ⟨p, demandPairs_subset_of_prefix
            ((List.prefix_append read [x]).trans within) pIn, rfl⟩)
        (List.mem_dedup.mpr (List.mem_map.mpr ⟨(r, x.attesterIndex),
          mem_demandPairs.mpr ⟨x, within.subset (by simp), ok, rfl⟩, rfl⟩)) noRoot
      rw [List.length_map, Array.length_toList, capped] at lt
      exact absurd groupLimit (Nat.not_le_of_lt lt)
  · rintro read x rest st st' split ⟨readPrefix, inv, cov⟩ stepped
    obtain ⟨groups, count⟩ := st
    rcases collectBody_ok stepped with ⟨full, ⟨⟩⟩ | ⟨_, _, stop⟩ | ⟨_, _, _, stop⟩
    · exact ⟨⟨read, readPrefix, inv⟩, atStop read groups count readPrefix inv cov full⟩
    · cases stop
    · cases stop
  · rintro ⟨groups, count⟩ ⟨readPrefix, inv, cov⟩
    exact ⟨⟨_, readPrefix, inv⟩, fun v vIn r ok =>
      cov v (.inr ⟨vIn, List.prefix_append pre suf⟩) r ok⟩

/-- The emission of one group, as the routine writes it. -/
def emitGroup (state : BeaconState preset .pq) :
    CollectorGroup → Except ProposerError (Attestation preset .pq) :=
  fun (_, data, members) => do
    let committees := sortedSet (members.map (·.committeeIndex))
    let mut bits := #[]
    for i in committees do
      let committee ← (getBeaconCommittee state data.slot i).mapError .accessor
      bits := bits ++ committee.map (fun v => members.any (fun m => m.attesterIndex == v))
    let ordered := members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex
    let bytes := ordered.foldl (fun acc s => acc ++ s.signature.toArray) #[]
    if h : bytes.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat *
        preset.MAX_COMMITTEES_PER_SLOT.toNat * XMSS_SIGNATURE_SIZE.toNat then
      return ⟨⟨bits, nofun⟩, data, (⟨bytes, h⟩ : XMSSSignatures preset),
        fun _ => ⟨Vector.ofFn fun i => committees.contains i.val.toUInt64⟩⟩
    else throw (.tooManyBits members.length (maxAttesters preset .pq))

/-! ## The emission of a group -/

/-- The loop of an emission reads each committee and appends the bits of its seats. -/
theorem committees_loop {state : BeaconState preset .pq} {slot : Slot}
    {f : ValidatorIndex → Bool} {l : List CommitteeIndex} {acc out : Array Bool}
    (looped : forIn l acc (fun i bits => do
      let c ← Except.mapError ProposerError.accessor (getBeaconCommittee state slot i)
      pure (ForInStep.yield (bits ++ Array.map f c))) = .ok out) :
    ∃ cs, List.Forall₂ (fun i c => getBeaconCommittee state slot i = .ok c) l cs ∧
      out = acc ++ (groupSeats cs).toArray.map f := by
  induction l generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at looped
    exact ⟨[], .nil, by simp [groupSeats, looped]⟩
  | cons i l ih =>
    rw [List.forIn_cons, bind_ok_iff] at looped
    obtain ⟨step, stepped, rest⟩ := looped
    cases read : getBeaconCommittee state slot i with
    | error e => simp [read, bind, Except.bind, Except.mapError] at stepped
    | ok c =>
      simp only [read, Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at stepped
      subst stepped
      obtain ⟨cs, reads, rfl⟩ := ih rest
      refine ⟨c :: cs, .cons read reads, ?_⟩
      apply Array.toList_inj.mp
      simp [groupSeats]

/-- The loop of an emission succeeds when each committee it reads has a value. -/
theorem committees_loop_ok {state : BeaconState preset .pq} {slot : Slot}
    {f : ValidatorIndex → Bool} {l : List CommitteeIndex} {acc : Array Bool}
    (reads : ∀ i ∈ l, ∃ c, getBeaconCommittee state slot i = .ok c) :
    ∃ out, forIn l acc (fun i bits => do
      let c ← Except.mapError ProposerError.accessor (getBeaconCommittee state slot i)
      pure (ForInStep.yield (bits ++ Array.map f c))) = .ok out := by
  induction l generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons i l ih =>
    obtain ⟨c, read⟩ := reads i (List.mem_cons_self ..)
    obtain ⟨out, rest⟩ := ih (acc := acc ++ Array.map f c)
      fun j mem => reads j (List.mem_cons_of_mem _ mem)
    refine ⟨out, ?_⟩
    rw [List.forIn_cons]
    simp only [read, Except.mapError, bind, Except.bind, pure, Except.pure]
    exact rest

/-- The signature bytes of ordered members are their signatures, concatenated. -/
theorem foldl_signatures (acc : Array UInt8) (l : List SingleAttestationPq) :
    l.foldl (fun acc s => acc ++ s.signature.toArray) acc =
      acc ++ (l.flatMap fun m => m.signature.toList).toArray := by
  induction l generalizing acc with
  | nil => simp
  | cons m l ih =>
    rw [List.foldl_cons, ih]
    apply Array.toList_inj.mp
    simp [Vector.toList]

/-- The packed signatures of a group have one signature of fixed size for each member. -/
theorem size_foldl_signatures (acc : Array UInt8) (l : List SingleAttestationPq) :
    (l.foldl (fun acc s => acc ++ s.signature.toArray) acc).size =
      acc.size + l.length * XMSS_SIGNATURE_SIZE.toNat := by
  induction l generalizing acc with
  | nil => simp
  | cons m l ih =>
    rw [List.foldl_cons, ih]
    simp only [Array.size_append, Vector.size_toArray, List.length_cons, Nat.succ_mul]
    omega

/-- An emitted attestation has the data of its group, the bits of its seats in the committees it
reads, and the signatures of its members in order of index. -/
theorem emitGroup_ok {state : BeaconState preset .pq} {key : Root} {data : AttestationData}
    {members : List SingleAttestationPq} {a : Attestation preset .pq}
    (emitted : emitGroup state (key, data, members) = .ok a) :
    ∃ committees : List (Array ValidatorIndex),
      List.Forall₂ (fun i c => getBeaconCommittee state data.slot i = .ok c)
        (sortedSet (members.map (·.committeeIndex))) committees ∧
      a.data = data ∧
      a.aggregationBits.bits = (groupSeats committees).toArray.map
        (fun v => members.any (fun m => m.attesterIndex == v)) ∧
      (a.committeeBits (by decide)).bits = Vector.ofFn (fun i =>
        (sortedSet (members.map (·.committeeIndex))).contains i.val.toUInt64) ∧
      (a.signature.xmss (Nat.le_refl _)).data =
        ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).flatMap
          (fun m => m.signature.toList)).toArray := by
  simp only [emitGroup] at emitted
  obtain ⟨bits, looped, emitted⟩ := bind_ok_iff.mp emitted
  obtain ⟨committees, reads, rfl⟩ := committees_loop looped
  split at emitted
  · simp only [pure, Except.pure, Except.ok.injEq] at emitted
    subst emitted
    refine ⟨committees, reads, rfl, by simp, rfl, ?_⟩
    change List.foldl (fun acc (s : SingleAttestationPq) => acc ++ s.signature.toArray) #[]
      (members.mergeSort fun a b => decide (a.attesterIndex ≤ b.attesterIndex)) = _
    rw [foldl_signatures, Array.empty_append]
  · cases emitted

/-! ## Distinct seats -/

/-- A beacon committee has no repeated member: `getBeaconCommittee_nodup` of
`Proofs/Accessors.lean`, which is private there.

Its index must be below the count of its slot, and the registry must stay within its limit.

The bounds of its epoch must fit in 64 bits. -/
private theorem committee_nodup {state : BeaconState preset .pq}
    (within : state.RegistryWithinLimit) {slot : Slot} {index : CommitteeIndex}
    (below : index < getCommitteeCountPerSlot state (computeEpochAtSlot preset slot))
    (fits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
      ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee) :
    committee.toList.Nodup := by
  obtain ⟨seed, position, count, -, positionEq, countEq, committeeOk⟩ :=
    getBeaconCommittee_ok computed
  have nodup : (getActiveValidatorIndices state
      (computeEpochAtSlot preset slot)).toArray.toList.Nodup := by
    simpa [List.Nodup] using (getActiveValidatorIndices_sorted within _).imp UInt64.ne_of_lt
  have countFits : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray.size *
      count.toNat < 2 ^ 64 := by
    rw [countEq]
    simpa using fits
  generalize perSlotEq : (getCommitteeCountPerSlot state
    (computeEpochAtSlot preset slot)).toNat = perSlot at *
  generalize epochLength : preset.SLOTS_PER_EPOCH.toNat = length at *
  have indexLt : index.toNat < perSlot := perSlotEq ▸ UInt64.lt_iff_toNat_lt.mp below
  have lengthPos : 0 < length := by
    have nonzero := count_ne_zero_of_computeCommittee committeeOk
    refine Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp ?_)
    rw [countEq, zero, Nat.mul_zero]
    rfl
  have modLt : (slot % preset.SLOTS_PER_EPOCH).toNat < length := by
    rw [UInt64.toNat_mod, epochLength]
    exact Nat.mod_lt _ lengthPos
  -- The earlier slots of the epoch, then the index, stay below the count of the epoch.
  have positionLt : position < count := by
    rw [UInt64.lt_iff_toNat_lt, positionEq, countEq]
    calc (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot + index.toNat
        < (slot % preset.SLOTS_PER_EPOCH).toNat * perSlot + perSlot := by omega
      _ = ((slot % preset.SLOTS_PER_EPOCH).toNat + 1) * perSlot := (Nat.succ_mul _ _).symm
      _ ≤ length * perSlot := Nat.mul_le_mul_right _ modLt
      _ = perSlot * length := Nat.mul_comm _ _
  have sizeFits : (getActiveValidatorIndices state
      (computeEpochAtSlot preset slot)).toArray.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
      (Nat.zero_lt_of_lt (UInt64.lt_iff_toNat_lt.mp positionLt))) countFits
  have small := le_of_computeCommittee sizeFits committeeOk
  rw [computeCommittee_eq positionLt small countFits, Except.ok.injEq] at committeeOk
  subst committeeOk
  -- The committee is a slice of a permutation of the active indices.
  rw [List.toList_toArray]
  exact ((Shuffle.shuffledIndices_perm preset seed sizeFits).nodup_iff.mpr nodup).sublist
    ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-- An entry of the right list of a pointwise relation is related to an entry of the left. -/
private theorem exists_of_mem_forall₂ {α β : Type} {R : α → β → Prop} {l₁ : List α}
    {l₂ : List β} (rel : List.Forall₂ R l₁ l₂) {b : β} (mem : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction rel with
  | nil => cases mem
  | @cons a b' as bs head _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨a, List.mem_cons_self .., head⟩
    · obtain ⟨a', aIn, related⟩ := ih later
      exact ⟨a', List.mem_cons_of_mem _ aIn, related⟩

/-- Committees of one slot at distinct indices below its count hold distinct seats. -/
theorem groupSeats_nodup {state : BeaconState preset .pq} (within : state.RegistryWithinLimit)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {slot : Slot} {indices : List CommitteeIndex} (distinct : indices.Nodup)
    (below : ∀ i ∈ indices, i < getCommitteeCountPerSlot state (computeEpochAtSlot preset slot))
    {committees : List (Array ValidatorIndex)}
    (reads : List.Forall₂ (fun i c => getBeaconCommittee state slot i = .ok c) indices
      committees) :
    (groupSeats committees).Nodup := by
  have fits := (committeeCount_fits (computeEpochAtSlot preset slot) room).2
  induction reads with
  | nil => exact List.nodup_nil
  | @cons i c is cs read rest ih =>
    have tailDistinct := (List.nodup_cons.mp distinct)
    rw [groupSeats, List.flatMap_cons, List.nodup_append]
    refine ⟨committee_nodup within (below i (List.mem_cons_self ..)) fits read,
      ih tailDistinct.2 (fun j mem => below j (List.mem_cons_of_mem _ mem)), ?_⟩
    intro v vIn w wIn same
    subst same
    obtain ⟨c', cIn, vIn'⟩ := List.mem_flatMap.mp wIn
    -- The committee that holds `v` again is read at an index of the tail.
    obtain ⟨j, jIn, read'⟩ := exists_of_mem_forall₂ rest cIn
    have same := (eq_of_mem_getBeaconCommittee within rfl (below i (List.mem_cons_self ..))
      (below j (List.mem_cons_of_mem _ jIn)) fits read read' (Array.mem_toList_iff.mp vIn)
      (Array.mem_toList_iff.mp vIn')).2
    exact tailDistinct.1 (same ▸ jIn)

/-- The collector is its loop, then the emission of each group. -/
theorem computeBlockAttestations_eq {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq} :
    computeBlockAttestations config checks state singles =
      (forIn singles ((#[] : Array CollectorGroup), 0) (collectBody config checks state)) >>=
        fun r => r.1.mapM (emitGroup state) :=
  rfl

/-! ## The collector -/

/-- An eligible single has a committee index below the count of its slot, a committee with its
attester, a domain and signing root that its signature verifies at, and the root of its data. -/
theorem collectCheck_some {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq} {r : Root}
    (eligible : collectCheck config checks state s = .ok (some r)) :
    s.committeeIndex < getCommitteeCountPerSlot state (computeEpochAtSlot preset s.data.slot) ∧
    (∃ committee, getBeaconCommittee state s.data.slot s.committeeIndex = .ok committee ∧
      s.attesterIndex ∈ committee) ∧
    (∃ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) = .ok domain ∧
      computeSigningRoot s.data domain = .ok root ∧
      checks.xmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex) root
        s.signature = true) ∧
    SszType.hashTreeRoot s.data = .ok r := by
  unfold collectCheck at eligible
  by_cases outside : s.committeeIndex ≥ getCommitteeCountPerSlot state
      (computeEpochAtSlot preset s.data.slot)
  · simp [outside, pure, Except.pure] at eligible
  simp only [outside, ↓reduceIte] at eligible
  refine ⟨UInt64.not_le.mp outside, ?_⟩
  cases committeeOk : getBeaconCommittee state s.data.slot s.committeeIndex with
  | error e => simp [committeeOk, bind, Except.bind, Except.mapError] at eligible
  | ok committee =>
  simp only [committeeOk, Except.mapError, bind, Except.bind] at eligible
  by_cases absent : (!committee.contains s.attesterIndex) = true
  · simp only [absent, ↓reduceIte, pure, Except.pure] at eligible
    cases eligible
  simp only [absent, Bool.false_eq_true, ↓reduceIte] at eligible
  cases domainOk : getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) with
  | error e => simp [domainOk] at eligible
  | ok domain =>
  simp only [domainOk] at eligible
  cases rootOk : computeSigningRoot s.data domain with
  | error e => simp [rootOk] at eligible
  | ok root =>
  simp only [rootOk] at eligible
  by_cases bad : (!checks.xmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex)
      root s.signature) = true
  · simp only [bad, ↓reduceIte, pure, Except.pure] at eligible
    cases eligible
  simp only [bad, Bool.false_eq_true, ↓reduceIte] at eligible
  cases dataRootOk : SszType.hashTreeRoot s.data with
  | error e => simp [dataRootOk] at eligible
  | ok dataRoot =>
  simp only [dataRootOk, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at eligible
  subst eligible
  exact ⟨⟨committee, rfl, by simpa using absent⟩,
    ⟨domain, root, rfl, rootOk, by simpa using bad⟩, rfl⟩

/-- A step of the loop succeeds when every read of the checks of its single succeeds. -/
theorem collectBody_exists_ok {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq}
    (reads : ∃ result, collectCheck config checks state s = .ok result)
    (acc : Array CollectorGroup × Nat) :
    ∃ step, collectBody config checks state s acc = .ok step := by
  obtain ⟨result, checked⟩ := reads
  obtain ⟨groups, count⟩ := acc
  unfold collectBody
  unfold collectCheck at checked
  by_cases full : (count == preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) = true
  · exact ⟨_, by simp only [full, ↓reduceIte]; rfl⟩
  simp only [full, Bool.false_eq_true, ↓reduceIte]
  by_cases outside : s.committeeIndex ≥ getCommitteeCountPerSlot state
      (computeEpochAtSlot preset s.data.slot)
  · exact ⟨_, by simp only [outside, ↓reduceIte]; rfl⟩
  simp only [outside, ↓reduceIte] at checked ⊢
  cases committeeOk : getBeaconCommittee state s.data.slot s.committeeIndex with
  | error e => simp [committeeOk, bind, Except.bind, Except.mapError] at checked
  | ok committee =>
  simp only [committeeOk, Except.mapError, bind, Except.bind] at checked ⊢
  by_cases absent : (!committee.contains s.attesterIndex) = true
  · exact ⟨_, by simp only [absent, ↓reduceIte]; rfl⟩
  simp only [absent, Bool.false_eq_true, ↓reduceIte] at checked ⊢
  cases domainOk : getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) with
  | error e => simp [domainOk] at checked
  | ok domain =>
  simp only [domainOk] at checked ⊢
  cases rootOk : computeSigningRoot s.data domain with
  | error e => simp [rootOk] at checked
  | ok root =>
  simp only [rootOk] at checked ⊢
  by_cases bad : (!checks.xmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex)
      root s.signature) = true
  · exact ⟨_, by simp only [bad, ↓reduceIte]; rfl⟩
  simp only [bad, Bool.false_eq_true, ↓reduceIte] at checked ⊢
  cases dataRootOk : SszType.hashTreeRoot s.data with
  | error e => simp [dataRootOk] at checked
  | ok dataRoot =>
  (repeat' split) <;> first | exact ⟨_, rfl⟩ | simp_all

/-- A loop whose every step succeeds succeeds. -/
private theorem forIn_exists_ok {α σ ε : Type} {xs : List α}
    {body : α → σ → Except ε (ForInStep σ)} (init : σ)
    (steps : ∀ x ∈ xs, ∀ s, ∃ step, body x s = .ok step) :
    ∃ out, forIn xs init body = .ok out := by
  induction xs generalizing init with
  | nil => exact ⟨init, rfl⟩
  | cons x xs ih =>
    obtain ⟨step, stepped⟩ := steps x (List.mem_cons_self ..) init
    rw [List.forIn_cons, stepped]
    cases step with
    | done s => exact ⟨s, rfl⟩
    | yield s => exact ih s fun y mem => steps y (List.mem_cons_of_mem _ mem)

/-- A pointwise relation carries to another one that holds of related entries. -/
private theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (rel : List.Forall₂ R l₁ l₂) (imp : ∀ a ∈ l₁, ∀ b, R a b → S a b) :
    List.Forall₂ S l₁ l₂ := by
  induction rel with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (imp _ (List.mem_cons_self ..) _ head)
      (ih fun a mem b related => imp a (List.mem_cons_of_mem _ mem) b related)

/-- A successful map over a list relates its entries to the outputs, in order. -/
private theorem forall₂_of_mapM {α β ε : Type} {f : α → Except ε β} {xs : List α}
    {ys : List β} (mapped : xs.mapM f = .ok ys) :
    List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at mapped
    subst mapped
    exact .nil
  | cons x rest ih =>
    obtain ⟨y, ys', head, tail, rfl⟩ := mapM_cons_ok.mp mapped
    exact .cons head (ih tail)

/-- A successful map over an array relates its entries to the outputs, in order. -/
private theorem forall₂_of_array_mapM {α β ε : Type} {f : α → Except ε β} {xs : Array α}
    {ys : Array β} (mapped : xs.mapM f = .ok ys) :
    List.Forall₂ (fun x y => f x = .ok y) xs.toList ys.toList := by
  rw [Array.mapM_eq_mapM_toList] at mapped
  cases listed : xs.toList.mapM f with
  | error e => rw [listed] at mapped; cases mapped
  | ok zs =>
    rw [listed] at mapped
    cases (Except.ok.inj mapped : zs.toArray = ys)
    exact forall₂_of_mapM listed

/-- A group holds at most the pairs of all groups. -/
private theorem length_le_admittedPairs {l : List CollectorGroup} {g : CollectorGroup}
    (mem : g ∈ l) : g.2.2.length ≤ (admittedPairs l).length := by
  induction l with
  | nil => cases mem
  | cons h l ih =>
    simp only [admittedPairs, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · have := ih later
      omega

/-- The group facts of an emitted group, from the invariant of the loop. -/
private theorem collectedGroup_of_inv {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (within : state.RegistryWithinLimit)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (sameData : SameDataAtRoot config checks state singles) (readIn : read ⊆ singles)
    (inv : CollectInv config checks state read groups count) {g : CollectorGroup}
    (gIn : g ∈ groups.toList) {a : Attestation preset .pq} (emitted : emitGroup state g = .ok a) :
    CollectedGroup config checks state singles g.2.1 g.2.2 a := by
  obtain ⟨key, data, members⟩ := g
  obtain ⟨nonempty, ⟨w, wIn, wData⟩, eligible⟩ := inv.group _ gIn
  -- Every member has the data of the group, by the witness of that data.
  have memberData : ∀ m ∈ members, m.data = data := fun m mIn =>
    (sameData m (readIn (eligible m mIn).1) w (readIn (eligible w wIn).1) key
      (eligible m mIn).2 (eligible w wIn).2).trans wData
  obtain ⟨committees, reads, sameData', bits, committeeBits, signature⟩ := emitGroup_ok emitted
  -- The pairs of the group have no repeat, so neither do its attesters.
  have pairsNodup : (members.map fun m => (key, m.attesterIndex)).Nodup :=
    (List.nodup_flatMap.mp inv.pairs).1 _ gIn
  have attestersNodup : (members.map (·.attesterIndex)).Nodup := by
    rw [show (members.map fun m => (key, m.attesterIndex)) =
      (members.map (·.attesterIndex)).map (Prod.mk key) by simp] at pairsNodup
    exact pairsNodup.of_map _
  -- Each index of the group is that of an eligible member.
  have indexOf : ∀ i ∈ sortedSet (members.map (·.committeeIndex)),
      ∃ m ∈ members, m.committeeIndex = i := by
    intro i mem
    obtain ⟨m, mIn, rfl⟩ := List.mem_map.mp (mem_sortedSet.mp mem)
    exact ⟨m, mIn, rfl⟩
  refine ⟨sameData', nonempty, attestersNodup,
    fun m mIn => ⟨readIn (eligible m mIn).1, memberData m mIn, key, (eligible m mIn).2⟩,
    committees, reads, ?_, ?_, bits, committeeBits, signature⟩
  · refine groupSeats_nodup within room
      ((sortedSet_sorted _).imp fun lt => UInt64.ne_of_lt lt) (fun i mem => ?_) reads
    obtain ⟨m, mIn, rfl⟩ := indexOf i mem
    have below := (collectCheck_some (eligible m mIn).2).1
    rwa [memberData m mIn] at below
  · intro m mIn
    have mem : m.committeeIndex ∈ sortedSet (members.map (·.committeeIndex)) :=
      mem_sortedSet.mpr (List.mem_map_of_mem mIn)
    obtain ⟨c, cIn, read⟩ := exists_of_mem_forall₂ reads.flip mem
    obtain ⟨-, ⟨committee, committeeOk, attester⟩, -⟩ := collectCheck_some (eligible m mIn).2
    rw [memberData m mIn, read] at committeeOk
    cases committeeOk
    exact List.mem_flatMap.mpr ⟨c, cIn, Array.mem_toList_iff.mpr attester⟩

/-- Every successful run of the collector emits its groups in order, within both caps.

Each group has ordered members, which are eligible singles of the input with the data of the
group, the committees that the emission reads, distinct seats that hold every member, the bits
of those seats, and the signatures of its members in order of index.

The registry must stay within its limit, with room for the committees of an epoch, and eligible
singles with one data root must have one data. -/
theorem computeBlockAttestations_covers {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {pre suf : List SingleAttestationPq}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state (pre ++ suf) = .ok out)
    (within : state.RegistryWithinLimit)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The eligible pairs of the prefix, with earlier competition, fit both caps.
    (signatures : (demandPairs config checks state pre).length ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (groupLimit : ((demandPairs config checks state pre).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_ELECTRA.toNat)
    (sameData : SameDataAtRoot config checks state (pre ++ suf)) :
    ∃ groups, CollectedGroups config checks state (pre ++ suf) groups out ∧
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        ∃ g ∈ groups, g.1 = v.data ∧ ∃ m ∈ g.2, m.attesterIndex = v.attesterIndex := by
  rw [computeBlockAttestations_eq, bind_ok_iff] at computed
  obtain ⟨st, looped, emitted⟩ := computed
  obtain ⟨⟨read, readPrefix, inv⟩, cov⟩ := collect_loop looped signatures groupLimit
  have emits := forall₂_of_array_mapM emitted
  refine ⟨st.1.toList.map fun g => (g.2.1, g.2.2), ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using inv.sized
  · rw [← inv.counted] at *
    have capped := inv.capped
    rw [← inv.counted] at capped
    simpa [admittedPairs, List.length_flatMap, Function.comp_def] using capped
  · rw [List.forall₂_map_left_iff]
    exact forall₂_imp_mem emits fun g gIn a emitted =>
      collectedGroup_of_inv within room sameData readPrefix.subset inv gIn emitted
  · intro v vIn r eligible
    have held := cov v vIn r eligible
    simp only [admittedPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at held
    obtain ⟨g, gIn, m, mIn, sameRoot, sameIndex⟩ := held
    obtain ⟨-, ⟨w, wIn, wData⟩, members⟩ := inv.group g gIn
    refine ⟨(g.2.1, g.2.2), List.mem_map.mpr ⟨g, gIn, rfl⟩, ?_, m, mIn, sameIndex⟩
    rw [← wData]
    exact sameData w (readPrefix.subset (members w wIn).1) v (List.mem_append_left _ vIn) r
      (sameRoot ▸ (members w wIn).2) eligible

/-- Every successful run of the collector emits its groups in order, within both caps. -/
theorem computeBlockAttestations_groups {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles = .ok out)
    (within : state.RegistryWithinLimit)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (sameData : SameDataAtRoot config checks state singles) :
    ∃ groups, CollectedGroups config checks state singles groups out := by
  obtain ⟨groups, collected, -⟩ := computeBlockAttestations_covers (pre := []) (suf := singles)
    computed within room (by simp [demandPairs]) (by simp [demandPairs]) sameData
  exact ⟨groups, collected⟩

/-- The collector succeeds when every read of its checks succeeds, eligible singles with one data
root have one data, and the signature cap fits the signatures of an attestation. -/
theorem computeBlockAttestations_ok {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    (reads : ∀ s ∈ singles, ∃ result, collectCheck config checks state s = .ok result)
    (sameData : SameDataAtRoot config checks state singles)
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat) :
    ∃ out, computeBlockAttestations config checks state singles = .ok out := by
  obtain ⟨st, looped⟩ := forIn_exists_ok ((#[] : Array CollectorGroup), 0)
    fun s mem acc => collectBody_exists_ok (reads s mem) acc
  obtain ⟨⟨read, readPrefix, inv⟩, -⟩ := collect_loop (pre := []) (suf := singles) looped
    (by simp [demandPairs]) (by simp [demandPairs])
  obtain ⟨out, emitted⟩ := array_mapM_exists_ok (f := emitGroup state) (xs := st.1) fun g gIn => by
    obtain ⟨key, data, members⟩ := g
    have gIn' : (key, data, members) ∈ st.1.toList := Array.mem_toList_iff.mpr gIn
    obtain ⟨-, ⟨w, wIn, wData⟩, eligible⟩ := inv.group _ gIn'
    have memberData : ∀ m ∈ members, m.data = data := fun m mIn =>
      (sameData m (readPrefix.subset (eligible m mIn).1) w (readPrefix.subset (eligible w wIn).1)
        key (eligible m mIn).2 (eligible w wIn).2).trans wData
    simp only [emitGroup]
    obtain ⟨bits, loopOk⟩ := committees_loop_ok (state := state) (slot := data.slot)
      (f := fun v => members.any fun m => m.attesterIndex == v) (acc := #[])
      (l := sortedSet (members.map (·.committeeIndex))) fun i mem => by
        obtain ⟨m, mIn, rfl⟩ := List.mem_map.mp (mem_sortedSet.mp mem)
        obtain ⟨-, ⟨committee, committeeOk, -⟩, -⟩ := collectCheck_some (eligible m mIn).2
        rw [memberData m mIn] at committeeOk
        exact ⟨committee, committeeOk⟩
    rw [loopOk]
    -- The members number at most the pairs held, so at most the signature cap.
    have few : members.length ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
      refine Nat.le_trans (length_le_admittedPairs gIn') ?_
      rw [inv.counted]
      exact inv.capped
    have fits : (List.foldl (fun acc s => acc ++ s.signature.toArray) #[]
        (members.mergeSort fun a b => decide (a.attesterIndex ≤ b.attesterIndex))).size ≤
        preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat *
          XMSS_SIGNATURE_SIZE.toNat := by
      rw [size_foldl_signatures, List.length_mergeSort, Array.size_empty, Nat.zero_add]
      exact Nat.mul_le_mul_right _ (few.trans budget)
    simp only [bind, Except.bind, fits, ↓reduceDIte]
    exact ⟨_, rfl⟩
  exact ⟨out, by rw [computeBlockAttestations_eq, looped]; exact emitted⟩

/-! ## The signature count of the groups -/

/-- An emitted group sets one bit for each distinct member, by `count_pqGroupBits`. -/
theorem CollectedGroup.count_bits {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {data : AttestationData} {members : List SingleAttestationPq}
    {a : Attestation preset .pq}
    (group : CollectedGroup config checks state singles data members a) :
    a.aggregationBits.bits.count true = (members.map (·.attesterIndex)).toFinset.card := by
  obtain ⟨-, -, -, -, committees, -, distinct, covered, bits, -⟩ := group
  rw [bits, ← Array.count_toList, Array.toList_map, List.toList_toArray]
  exact count_pqGroupBits members (groupSeats committees) distinct covered

/-- The emitted groups give the premise of `signatureCount_of_pqGroups`, for a body whose
attestations are the output. -/
theorem CollectedGroups.counts {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {groups : List (AttestationData × List SingleAttestationPq)}
    {out : Array (Attestation preset .pq)}
    (collected : CollectedGroups config checks state singles groups out) :
    List.Forall₂ (fun a members => a.aggregationBits.bits.count true =
      (members.map SingleAttestationPq.attesterIndex).toFinset.card)
      out.toList (groups.map (·.2)) := by
  rw [List.forall₂_map_right_iff]
  exact forall₂_imp_mem collected.2.2.flip fun _ _ _ group => CollectedGroup.count_bits group

/-! ## The preset bounds -/

/-- The registry within its limit leaves room for the committees of every epoch, when the limit
leaves that room. -/
theorem committeeRoom_of_within {state : BeaconState preset .pq}
    (within : state.RegistryWithinLimit)
    (limitRoom : preset.VALIDATOR_REGISTRY_LIMIT.toNat *
      (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ within)) limitRoom

/-- The mainnet limit leaves room for the committees: `2^40 × 65 × 32 < 2^64`. -/
theorem mainnet_limitRoom :
    Preset.mainnet.VALIDATOR_REGISTRY_LIMIT.toNat *
      (Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      Preset.mainnet.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  decide

/-- The minimal limit leaves room for the committees: `2^40 × 5 × 8 < 2^64`. -/
theorem minimal_limitRoom :
    Preset.minimal.VALIDATOR_REGISTRY_LIMIT.toNat *
      (Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      Preset.minimal.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  decide

/-- The mainnet signature cap fits an attestation: `1024 ≤ 2048 × 64`. -/
theorem mainnet_signatureBudget :
    Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      Preset.mainnet.MAX_VALIDATORS_PER_COMMITTEE.toNat *
        Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat := by
  decide

/-- The minimal signature cap fits an attestation: `128 ≤ 2048 × 4`. -/
theorem minimal_signatureBudget :
    Preset.minimal.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      Preset.minimal.MAX_VALIDATORS_PER_COMMITTEE.toNat *
        Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat := by
  decide

end EthLib.Consensus
