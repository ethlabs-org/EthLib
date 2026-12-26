module

public import EthLib.Consensus.HonestProposer
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.PqGroupCount
public import EthLib.Consensus.Proofs.HonestAggregation
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Base.Proofs.MapM
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Forall2
import EthLib.Base.Proofs.Forall2
import EthLib.Consensus.Proofs.Transition.AttestationAccepted

/-!
# Proofs: the PQ attestations of an honest block

From PQ an honest proposer collects single attestations with the routine `computeBlockAttestations`.

It puts them into groups, one group for each root of attestation data.

It skips a single that fails a check, and one whose attester its group already has.

It also skips a new root once the groups reach `MAX_ATTESTATIONS_PQ`.

It skips an orbit single once it holds `MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK` orbit singles.

It stops once it holds its signature budget.

The budget is `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` less the signatures of the attester slashings.

This file proves three facts about a successful run.

* `computeBlockAttestations_groups`: each emitted attestation is the group of its ordered members.
  It has their committees, distinct seats, bits and signatures.
* `computeBlockAttestations_covers`: each eligible single of a prefix is covered.
  That needs the eligible pairs of that prefix to fit the signature and group caps.
  At most the orbit cap of the prefix's singles may be orbit singles.
* `computeBlockAttestations_ok`: the run succeeds when every check reads.
  It also needs the data of one root to agree, and the signature cap to fit an attestation.
  The signatures of the attester slashings must be within the signature cap.

It also gives the reads of the attestation step of an emitted group.

* `collectCheck_of_pqSignedDuty`: a signed duty is eligible when its data passes the block checks.
  This needs the attesting sets in range.
* `CollectedGroup.transport`: a group keeps its facts in a state with the same reads.
* `CollectedGroup.reads`: the step reads of a group pass.
  They are its committees, its signers in order of index, and its signatures.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset}

/-- A group of the collector: the root of its data, its data and its members, newest first. -/
abbrev CollectorGroup := Root × AttestationData × List SingleAttestationPq

/-- No attester slashing carries no signature. -/
@[simp] theorem slashingSignatureCount_nil {fork : Fork} :
    slashingSignatureCount ([] : List (AttesterSlashing preset fork)) = 0 :=
  rfl

/-- The checks of the collector on one single attestation, in its order, without its two caps.

It gives the root of the data of an eligible single, and nothing for a single the collector skips.

It fails when a read on the branch of the single fails. -/
def collectCheck (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (s : SingleAttestationPq) : Except ProposerError (Option Root) := do
  if !(← singleDataIncludable state s.data) then return none
  let perSlot ← (getCommitteeCountPerSlotChecked state s.data.target.epoch).mapError .accessor
  if s.committeeIndex ≥ perSlot then return none
  let committee ← (getBeaconCommittee state s.data.slot s.committeeIndex).mapError .accessor
  if !committee.contains s.attesterIndex then return none
  let domain ← (getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch)).mapError
    .accessor
  let attester ← (getValidator state s.attesterIndex).mapError .accessor
  let root ← (computeSigningRoot s.data domain).mapError .ssz
  if !checks.xmssVerify attester.xmssPubkey (pqSigningMessage root) s.signature then return none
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

The data is the data that the group keeps.

The committees are those that the emission reads, in its order.

The bits mark the seats of the members. -/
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
      ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).map
        (·.signature)).toArray

/-- The orbit read of the collector on a single (izar `validator.md:451–452` at 51803c2f4).

It reads whether the attester is in the orbit of the attesting set of the epoch of the slot.

It fails when that set is not held. -/
def collectOrbit (state : BeaconState preset .pq) (s : SingleAttestationPq) :
    Except ProposerError Bool := do
  let set ← (getAttestingSet state (by decide) (computeEpochAtSlot preset s.data.slot)).mapError
    .accessor
  return set.orbit.data.contains s.attesterIndex

/-- Whether a single is an orbit single: the orbit read gives true. -/
def isOrbitSingle (state : BeaconState preset .pq) (s : SingleAttestationPq) : Bool :=
  match collectOrbit state s with
  | .ok orbit => orbit
  | .error _ => false

/-- All emitted groups, in output order, within the caps of the collector.

The signatures of the block's attester slashings count toward the signature cap.

At most `MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK` members are orbit singles. -/
def CollectedGroups (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (singles : List SingleAttestationPq)
    (attesterSlashings : List (AttesterSlashing preset .pq))
    (groups : List (AttestationData × List SingleAttestationPq))
    (out : Array (Attestation preset .pq)) : Prop :=
  groups.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat ∧
  (groups.map (·.2.length)).sum + slashingSignatureCount attesterSlashings ≤
    preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ∧
  List.Forall₂ (fun g a => CollectedGroup config checks state singles g.1 g.2 a) groups out.toList ∧
  (groups.map fun g => (g.2.filter (isOrbitSingle state)).length).sum ≤
    preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat

/-! ## The loop of the collector -/

/-- One step of the loop of the collector, as the routine elaborates it.

The loop stops at `signatureBudget` signatures.

Its state is the groups, the count of signatures and the count of orbit signatures. -/
def collectBody (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (signatureBudget : Nat) (s : SingleAttestationPq) (acc : Array CollectorGroup × Nat × Nat) :
    Except ProposerError (ForInStep (Array CollectorGroup × Nat × Nat)) :=
  let groups := acc.fst
  let count := acc.snd.fst
  let orbitCount := acc.snd.snd
  if count == signatureBudget then pure (.done (groups, count, orbitCount))
  else
    do
    let includable ← singleDataIncludable state s.data
    if !includable then pure (.yield (groups, count, orbitCount))
    else do
    let epoch := computeEpochAtSlot preset s.data.slot
    let perSlot ← Except.mapError ProposerError.accessor
      (getCommitteeCountPerSlotChecked state s.data.target.epoch)
    if s.committeeIndex ≥ perSlot then pure (.yield (groups, count, orbitCount))
    else do
      let committee ← Except.mapError ProposerError.accessor
        (getBeaconCommittee state s.data.slot s.committeeIndex)
      if !committee.contains s.attesterIndex then pure (.yield (groups, count, orbitCount))
      else do
        let domain ← Except.mapError ProposerError.accessor
          (getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch))
        let attester ← Except.mapError ProposerError.accessor (getValidator state s.attesterIndex)
        let root ← Except.mapError ProposerError.ssz (computeSigningRoot s.data domain)
        if !checks.xmssVerify attester.xmssPubkey (pqSigningMessage root) s.signature then
          pure (.yield (groups, count, orbitCount))
        else do
          let set ← Except.mapError ProposerError.accessor
            (getAttestingSet state (by decide) epoch)
          let isOrbit := set.orbit.data.contains s.attesterIndex
          if isOrbit && orbitCount == preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat then
            pure (.yield (groups, count, orbitCount))
          else do
            let dataRoot ← Except.mapError ProposerError.ssz (SszType.hashTreeRoot s.data)
            let jp : Unit → Array CollectorGroup →
                Except ProposerError (ForInStep (Array CollectorGroup × Nat × Nat)) :=
              fun _ groups =>
                let count := count + 1
                if isOrbit then
                  let orbitCount := orbitCount + 1
                  pure (.yield (groups, count, orbitCount))
                else pure (.yield (groups, count, orbitCount))
            match groups.findFinIdx? (fun g => g.fst == dataRoot) with
            | some i =>
              match groups[i] with
              | (key, data, members) =>
                if members.any (fun m => m.attesterIndex == s.attesterIndex) then
                  pure (.yield (groups, count, orbitCount))
                else jp () (groups.set i (key, data, s :: members))
            | _ =>
              if groups.size == preset.MAX_ATTESTATIONS_PQ.toNat then
                pure (.yield (groups, count, orbitCount))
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
    if groups.size == preset.MAX_ATTESTATIONS_PQ.toNat then (groups, count)
    else (groups.push (r, s.data, [s]), count + 1)

/-- The admission with the orbit count: it rises with the count when the single is an orbit single.
-/
def collectAdmitOrbit (groups : Array CollectorGroup) (count orbitCount : Nat)
    (s : SingleAttestationPq) (r : Root) (orbit : Bool) : Array CollectorGroup × Nat × Nat :=
  ((collectAdmit (preset := preset) groups count s r).1,
    (collectAdmit (preset := preset) groups count s r).2,
    if orbit then orbitCount + ((collectAdmit (preset := preset) groups count s r).2 - count)
    else orbitCount)

/-- The data checks of `is_valid_single_attestation_for_block`, as facts on the data.

They are the conditions that attestation processing puts on an attestation's data. -/
structure IncludableData {fork : Base.Fork} (state : BeaconState preset fork)
    (data : AttestationData) : Prop where
  /-- The target is not before the previous epoch. -/
  afterPrevious : getPreviousEpoch state ≤ data.target.epoch
  /-- The target is not after the current epoch. -/
  beforeCurrent : data.target.epoch ≤ getCurrentEpoch state
  /-- The target is the epoch of the slot. -/
  slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot
  /-- The inclusion delay has passed. -/
  early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat
  /-- The data index is 0 or 1, and 0 for a vote for the block of its own slot. -/
  indexed : data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0)
  /-- The source is the justified checkpoint of the target's epoch. -/
  source : data.source = if data.target.epoch = getCurrentEpoch state then
    state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint

/-- Data that passes the data checks meets them as facts. -/
theorem singleDataIncludable_eq_true {state : BeaconState preset .pq} {data : AttestationData}
    (ok : singleDataIncludable state data = .ok true) : IncludableData state data := by
  unfold singleDataIncludable at ok
  by_cases low : data.target.epoch < getPreviousEpoch state
  · simp [low, pure, Except.pure] at ok
  by_cases high : data.target.epoch > getCurrentEpoch state
  · simp [low, high, pure, Except.pure] at ok
  by_cases slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot
  swap
  · simp [low, high, slotEpoch, pure, Except.pure] at ok
  have matchesSlot : ¬data.target.epoch ≠ computeEpochAtSlot preset data.slot :=
    fun different => different slotEpoch
  rw [ite_eq_right low, ite_eq_right high, ite_eq_right matchesSlot] at ok
  cases add : addChecked data.slot preset.MIN_ATTESTATION_INCLUSION_DELAY with
  | error e => simp [add, Except.mapError, bind, Except.bind] at ok
  | ok earliest =>
  obtain ⟨-, sum⟩ := addChecked_ok_iff.mp add
  simp only [add, Except.mapError, bind, Except.bind] at ok
  by_cases late : earliest > state.slot
  · simp [late, pure, Except.pure] at ok
  simp only [late, ↓reduceIte] at ok
  by_cases wide : data.index ≥ 2
  · simp [wide, pure, Except.pure] at ok
  simp only [wide, ↓reduceIte] at ok
  cases same : isAttestationSameSlot state data with
  | error e => simp [same] at ok
  | ok sameSlot =>
  simp only [same] at ok
  by_cases mismatch : (sameSlot && decide (data.index ≠ 0)) = true
  · rw [ite_eq_left mismatch] at ok
    simp [pure, Except.pure] at ok
  rw [ite_eq_right mismatch] at ok
  refine ⟨UInt64.not_lt.mp low, UInt64.not_lt.mp high, slotEpoch, ?_, ⟨?_, ?_⟩, ?_⟩
  · have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp late)
    omega
  · exact UInt64.not_le.mp wide
  · intro sameOk
    rw [same, Except.ok.injEq] at sameOk
    subst sameOk
    simpa using mismatch
  · split
    · rename_i current
      simpa [current, pure, Except.pure] using ok
    · rename_i other
      simpa [other, pure, Except.pure] using ok

/-- Data that meets the data checks as facts passes them, once the same-slot read succeeds.

The inclusion delay bounds `data.slot + MIN_ATTESTATION_INCLUSION_DELAY` by the slot of the state.

So the checked sum succeeds. -/
theorem singleDataIncludable_of_includableData {state : BeaconState preset .pq}
    {data : AttestationData} (facts : IncludableData state data)
    (sameRead : ∃ same, isAttestationSameSlot state data = .ok same) :
    singleDataIncludable state data = .ok true := by
  obtain ⟨sameSlot, sameOk⟩ := sameRead
  have fits : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt facts.early state.slot.toNat_lt
  have notLow : ¬data.target.epoch < getPreviousEpoch state := UInt64.not_lt.mpr facts.afterPrevious
  have notHigh : ¬data.target.epoch > getCurrentEpoch state := UInt64.not_lt.mpr facts.beforeCurrent
  have notOther : ¬data.target.epoch ≠ computeEpochAtSlot preset data.slot :=
    not_not.mpr facts.slotEpoch
  have notLate : ¬data.slot + preset.MIN_ATTESTATION_INCLUSION_DELAY > state.slot := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, toNat_add_of_lt fits]
    have := facts.early
    omega
  have notWide : ¬data.index ≥ 2 := UInt64.not_le.mpr facts.indexed.1
  have notMismatch : (sameSlot && decide (data.index ≠ 0)) = false := by
    cases sameSlot
    · rfl
    · simp [facts.indexed.2 sameOk]
  unfold singleDataIncludable
  simp only [notLow, notHigh, notOther, ↓reduceIte, addChecked_of_lt fits, Except.mapError, bind,
    Except.bind, notLate, notWide, sameOk, notMismatch, Bool.false_eq_true]
  have source := facts.source
  split
  · rename_i current
    simp only [current, ↓reduceIte] at source
    simp [source, pure, Except.pure]
  · rename_i other
    simp only [other, ↓reduceIte] at source
    simp [source, pure, Except.pure]

/-- Data that meets the conditions of attestation processing passes the data checks.

So on such singles the collector skips none for its data, and it collects them as before.

The same-slot read succeeds, since the buffer of roots reaches two epochs back. -/
theorem singleDataIncludable_of_conditions {state : BeaconState preset .pq}
    {data : AttestationData} (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (recent : data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    (past : data.slot < state.slot)
    (early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (source : data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    (indexed : data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0)) :
    singleDataIncludable state data = .ok true := by
  have below := getPreviousEpoch_le state
  have facts : IncludableData state data := by
    refine ⟨?_, ?_, slotEpoch, early, indexed, source⟩
    · rcases recent with same | same <;> rw [same]
      · exact UInt64.le_refl _
      · exact below
    · rcases recent with same | same <;> rw [same]
      · exact below
      · exact UInt64.le_refl _
  -- The vote is at most two epochs less one slot before the state, which the buffer reaches.
  have currentNat := getCurrentEpoch_toNat state
  have previousNat := getPreviousEpoch_toNat state
  have targetNat : data.target.epoch.toNat = data.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [slotEpoch]
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have startLe : data.target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ data.slot.toNat := by
    rw [targetNat]
    exact Nat.div_mul_le_self _ _
  have stateBelow : state.slot.toNat <
      (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_EPOCH.toNat := by
    rw [currentNat, Nat.mul_comm]
    have := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have := Nat.mod_lt state.slot.toNat (by omega : 0 < preset.SLOTS_PER_EPOCH.toNat)
    omega
  have recentNat : (getCurrentEpoch state).toNat ≤ data.target.epoch.toNat + 1 := by
    rcases recent with same | same <;> rw [same] <;> omega
  have startHigh : (getCurrentEpoch state).toNat * preset.SLOTS_PER_EPOCH.toNat ≤
      data.target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat recentNat
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have pastNat := UInt64.lt_iff_toNat_lt.mp past
  exact singleDataIncludable_of_includableData facts
    (isAttestationSameSlot_exists (state := state) (data := data) pastNat slotRoom (by omega)
      (by omega))

/-- The data checks read only the slot, the two justified checkpoints and the block roots. -/
theorem singleDataIncludable_congr {s t : BeaconState preset .pq} (slot : t.slot = s.slot)
    (roots : t.blockRoots = s.blockRoots)
    (current : t.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint)
    (previous : t.previousJustifiedCheckpoint = s.previousJustifiedCheckpoint)
    (data : AttestationData) : singleDataIncludable t data = singleDataIncludable s data := by
  have currentEpoch : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, slot]
  have previousEpoch : getPreviousEpoch t = getPreviousEpoch s := by
    simp only [getPreviousEpoch, currentEpoch]
  simp only [singleDataIncludable, currentEpoch, previousEpoch, slot, current, previous,
    isAttestationSameSlot_congr slot roots data]

/-- The target of includable data is the previous or the current epoch. -/
theorem IncludableData.recent {fork : Base.Fork} {state : BeaconState preset fork}
    {data : AttestationData}
    (includable : IncludableData state data) :
    data.target.epoch = getPreviousEpoch state ∨ data.target.epoch = getCurrentEpoch state := by
  have low := UInt64.le_iff_toNat_le.mp includable.afterPrevious
  have high := UInt64.le_iff_toNat_le.mp includable.beforeCurrent
  unfold getPreviousEpoch saturatingSub at low ⊢
  split at low
  · rename_i positive
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt positive)] at low
    rcases Nat.lt_or_ge data.target.epoch.toNat (getCurrentEpoch state).toNat with below | above
    · left
      rw [ite_eq_left positive]
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt positive)]
      simp only [UInt64.toNat_one] at low ⊢
      omega
    · exact .inr (UInt64.toNat_inj.mp (by omega))
  · -- At epoch 0 or 1 the previous epoch is 0.
    rename_i notPositive
    have atMostOne : (getCurrentEpoch state).toNat ≤ 1 :=
      UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notPositive)
    rw [ite_eq_right notPositive]
    rcases Nat.eq_zero_or_pos data.target.epoch.toNat with zero | positive
    · exact .inl (UInt64.toNat_inj.mp (by simp [zero]))
    · exact .inr (UInt64.toNat_inj.mp (by omega))

/-- A vote at slot 0 is for the block of its own slot, without reading a root.

It is the same-slot read of the upstream tests `genesis_slot` and `genesis_slot_payload_present`.

The genesis lemmas cover the data checks of both tests.

Known answers cover one concrete genesis state.
The collector returns one attestation for data index 0 and none for index 1.
The block at slot 1 includes the attestation and produces the expected state. -/
theorem isAttestationSameSlot_of_slot_zero {state : BeaconState preset .pq}
    {data : AttestationData} (zero : data.slot = 0) :
    isAttestationSameSlot state data = .ok true := by
  simp [isAttestationSameSlot, zero, pure, Except.pure]

/-- A vote at slot 0 with data index 1 fails the data checks. -/
theorem singleDataIncludable_ne_of_slot_zero {state : BeaconState preset .pq}
    {data : AttestationData} (zero : data.slot = 0) (one : data.index = 1) :
    singleDataIncludable state data ≠ .ok true := fun ok =>
  absurd ((singleDataIncludable_eq_true ok).indexed.2 (isAttestationSameSlot_of_slot_zero zero))
    (by rw [one]; decide)

/-- The data checks of a vote at slot 0, read by the proposer of slot 1.

These are the preconditions of the upstream genesis tests.

The vote's target is epoch 0, the current epoch, and its source is the current justified checkpoint.

The inclusion delay is at most 1, so the inclusion delay has passed at slot 1. -/
theorem singleDataIncludable_genesis {state : BeaconState preset .pq} {data : AttestationData}
    (stateSlot : state.slot = 1) (zero : data.slot = 0) (target : data.target.epoch = 0)
    (delay : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    (current : getCurrentEpoch state = 0)
    (source : data.source = state.currentJustifiedCheckpoint) :
    singleDataIncludable state data = .ok (decide (data.index = 0)) := by
  have previous : getPreviousEpoch state = 0 := by
    simp [getPreviousEpoch, saturatingSub, current]
  have notLow : ¬data.target.epoch < getPreviousEpoch state := by
    rw [target, previous]; exact UInt64.lt_irrefl _
  have notHigh : ¬data.target.epoch > getCurrentEpoch state := by
    rw [target, current]; exact UInt64.lt_irrefl _
  have notOther : ¬data.target.epoch ≠ computeEpochAtSlot preset data.slot := by
    rw [target, zero]; simp [computeEpochAtSlot]
  have isCurrent : data.target.epoch = getCurrentEpoch state := by rw [target, current]
  have fits : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat < 2 ^ 64 := by
    rw [zero]; simp only [UInt64.toNat_zero]; omega
  have notLate : ¬data.slot + preset.MIN_ATTESTATION_INCLUSION_DELAY > state.slot := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, toNat_add_of_lt fits, stateSlot, zero]
    simp only [UInt64.toNat_zero, UInt64.toNat_one]
    omega
  unfold singleDataIncludable
  rw [ite_eq_right notLow, ite_eq_right notHigh, ite_eq_right notOther]
  simp only [↓reduceIte, addChecked_of_lt fits, Except.mapError, bind,
    Except.bind, notLate, isAttestationSameSlot_of_slot_zero zero, isCurrent, source]
  by_cases nonzero : data.index = 0
  · simp [nonzero, pure, Except.pure]
  · by_cases wide : data.index ≥ 2
    · simp [wide, nonzero, pure, Except.pure]
    · simp [wide, nonzero, pure, Except.pure]

/-- The upstream test `genesis_slot`: the vote of slot 0 with data index 0 passes the data checks.
-/
theorem singleDataIncludable_genesis_zero {state : BeaconState preset .pq}
    {data : AttestationData} (stateSlot : state.slot = 1) (zero : data.slot = 0)
    (target : data.target.epoch = 0) (delay : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    (current : getCurrentEpoch state = 0)
    (source : data.source = state.currentJustifiedCheckpoint) (index : data.index = 0) :
    singleDataIncludable state data = .ok true := by
  rw [singleDataIncludable_genesis stateSlot zero target delay current source, index]
  rfl

/-- The upstream test `genesis_slot_payload_present`: with data index 1 the checks return `false`.

They raise no error, so the collector skips the single (`collectBody_of_not_includable`). -/
theorem singleDataIncludable_genesis_one {state : BeaconState preset .pq}
    {data : AttestationData} (stateSlot : state.slot = 1) (zero : data.slot = 0)
    (target : data.target.epoch = 0) (delay : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    (current : getCurrentEpoch state = 0)
    (source : data.source = state.currentJustifiedCheckpoint) (index : data.index = 1) :
    singleDataIncludable state data = .ok false := by
  rw [singleDataIncludable_genesis stateSlot zero target delay current source, index]
  rfl

/-- The data of a single has a root. -/
private theorem hashTreeRoot_data (s : SingleAttestationPq) :
    ∃ root, SszType.hashTreeRoot s.data = .ok root :=
  SszType.hashTreeRoot_total (SszType.AlwaysSized.sized s.data)

/-- A loop step stops at the signature budget, skips a single, or admits one.

It skips an ineligible single, and an orbit single at the orbit cap. -/
theorem collectBody_ok {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {s : SingleAttestationPq}
    {groups : Array CollectorGroup}
    {count orbitCount : Nat} {step : ForInStep (Array CollectorGroup × Nat × Nat)}
    (stepped :
      collectBody config checks state signatureBudget s (groups, count, orbitCount) = .ok step) :
    (count = signatureBudget ∧ step = .done (groups, count, orbitCount)) ∨
    (count ≠ signatureBudget ∧
      collectCheck config checks state s = .ok none ∧ step = .yield (groups, count, orbitCount)) ∨
    (count ≠ signatureBudget ∧
      (∃ r, collectCheck config checks state s = .ok (some r)) ∧ collectOrbit state s = .ok true ∧
      orbitCount = preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ∧
      step = .yield (groups, count, orbitCount)) ∨
    (count ≠ signatureBudget ∧
      ∃ r orbit, collectCheck config checks state s = .ok (some r) ∧
        collectOrbit state s = .ok orbit ∧
        ¬(orbit = true ∧ orbitCount = preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) ∧
        step =
          .yield (collectAdmitOrbit (preset := preset) groups count orbitCount s r orbit)) := by
  unfold collectBody at stepped
  by_cases full : count = signatureBudget
  · left
    simp only [full, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped
    exact ⟨full, by rw [← stepped, full]⟩
  right
  have notFull : (count == signatureBudget) = false := by
    simpa using full
  simp only [notFull, Bool.false_eq_true, ↓reduceIte] at stepped
  unfold collectCheck collectOrbit
  -- A single whose data a block cannot include is skipped, like an ineligible one.
  cases includableOk : singleDataIncludable state s.data with
  | error e => simp [includableOk, bind, Except.bind] at stepped
  | ok includable =>
  simp only [includableOk, bind, Except.bind] at stepped ⊢
  cases includable
  · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped ⊢
    exact .inl ⟨full, trivial, stepped.symm⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at stepped ⊢
  -- The orbit read is at the epoch of the slot, which is the target epoch.
  rw [← (singleDataIncludable_eq_true includableOk).slotEpoch]
  cases perSlotOk : getCommitteeCountPerSlotChecked state s.data.target.epoch with
  | error e => simp [perSlotOk, Except.mapError] at stepped
  | ok perSlot =>
  simp only [perSlotOk, Except.mapError] at stepped ⊢
  by_cases outside : s.committeeIndex ≥ perSlot
  · simp only [outside, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped ⊢
    exact .inl ⟨full, trivial, stepped.symm⟩
  simp only [outside, ↓reduceIte] at stepped ⊢
  cases committeeOk : getBeaconCommittee state s.data.slot s.committeeIndex with
  | error e => simp [committeeOk] at stepped
  | ok committee =>
  simp only [committeeOk] at stepped ⊢
  by_cases absent : (!committee.contains s.attesterIndex) = true
  · simp only [absent, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped ⊢
    exact .inl ⟨full, trivial, stepped.symm⟩
  simp only [absent, Bool.false_eq_true, ↓reduceIte] at stepped ⊢
  cases domainOk : getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) with
  | error e => simp [domainOk] at stepped
  | ok domain =>
  simp only [domainOk] at stepped ⊢
  cases found : getValidator state s.attesterIndex with
  | error e => simp [found] at stepped
  | ok attester =>
  simp only [found] at stepped ⊢
  cases rootOk : computeSigningRoot s.data domain with
  | error e => simp [rootOk] at stepped
  | ok root =>
  simp only [rootOk] at stepped ⊢
  by_cases bad : (!checks.xmssVerify attester.xmssPubkey (pqSigningMessage root)
      s.signature) = true
  · simp only [bad, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at stepped ⊢
    exact .inl ⟨full, trivial, stepped.symm⟩
  simp only [bad, Bool.false_eq_true, ↓reduceIte] at stepped ⊢
  obtain ⟨dataRoot, dataRootOk⟩ := hashTreeRoot_data s
  rw [← (singleDataIncludable_eq_true includableOk).slotEpoch] at stepped
  cases setOk : getAttestingSet state (by decide) s.data.target.epoch with
  | error e => simp [setOk] at stepped
  | ok set =>
  simp only [setOk, dataRootOk, pure, Except.pure] at stepped ⊢
  right
  by_cases skip : (set.orbit.data.contains s.attesterIndex &&
      orbitCount == preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) = true
  · simp only [skip, ↓reduceIte, Except.ok.injEq] at stepped
    simp only [Bool.and_eq_true, beq_iff_eq] at skip
    exact .inl ⟨full, ⟨dataRoot, rfl⟩, by rw [skip.1], skip.2, stepped.symm⟩
  simp only [skip, Bool.false_eq_true, ↓reduceIte] at stepped
  simp only [Bool.and_eq_true, beq_iff_eq] at skip
  refine .inr ⟨full, dataRoot, set.orbit.data.contains s.attesterIndex, rfl, rfl, skip, ?_⟩
  unfold collectAdmitOrbit collectAdmit
  cases found : groups.findFinIdx? (fun g => g.fst == dataRoot) with
  | none =>
    simp only [found] at stepped ⊢
    by_cases o : s.attesterIndex ∈ set.orbit.data <;> split at stepped <;> split <;> simp_all
  | some i =>
    simp only [found] at stepped ⊢
    by_cases dup : ∃ x ∈ groups[i].2.2, x.attesterIndex = s.attesterIndex
    · simp_all
    · have fresh : (groups[i].2.2.any fun m => m.attesterIndex == s.attesterIndex) = false := by
        simpa using dup
      simp only [fresh, Bool.false_eq_true, ↓reduceIte] at stepped ⊢
      by_cases o : s.attesterIndex ∈ set.orbit.data <;> simp_all

/-- A single whose data fails the data checks leaves the loop's state as it is.

It uses no signature budget, and the order of the other singles is kept. -/
theorem collectBody_of_not_includable {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {s : SingleAttestationPq}
    {groups : Array CollectorGroup} {count orbitCount : Nat} (room : count ≠ signatureBudget)
    (skip : singleDataIncludable state s.data = .ok false) :
    collectBody config checks state signatureBudget s (groups, count, orbitCount) =
      .ok (.yield (groups, count, orbitCount)) := by
  have notFull : (count == signatureBudget) = false := by simpa using room
  simp [collectBody, notFull, skip, bind, Except.bind, pure, Except.pure]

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

/-- What a loop holds after reading the singles `read`, in groups `groups` and count `count`.

The loop stops at `signatureBudget` signatures. -/
structure CollectInv (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (signatureBudget : Nat) (read : List SingleAttestationPq)
    (groups : Array CollectorGroup) (count : Nat) : Prop where
  /-- No two groups have one root. -/
  roots : (groups.toList.map (·.1)).Nodup
  /-- No pair of root and attester is held twice. -/
  pairs : (admittedPairs groups.toList).Nodup
  /-- The count is the number of pairs held. -/
  counted : (admittedPairs groups.toList).length = count
  /-- The count stays within the signature budget. -/
  capped : count ≤ signatureBudget
  /-- The groups stay within the group cap. -/
  sized : groups.size ≤ preset.MAX_ATTESTATIONS_PQ.toNat
  /-- A group has a member, one with its data, and only eligible read singles of its root. -/
  group : ∀ g ∈ groups.toList, g.2.2 ≠ [] ∧ (∃ m ∈ g.2.2, m.data = g.2.1) ∧
    ∀ m ∈ g.2.2, m ∈ read ∧ collectCheck config checks state m = .ok (some g.1)

/-- The loop starts with no group. -/
theorem CollectInv.start {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} :
    CollectInv config checks state signatureBudget [] #[] 0 where
  roots := List.nodup_nil
  pairs := List.nodup_nil
  counted := rfl
  capped := Nat.zero_le _
  sized := Nat.zero_le _
  group := by simp

/-- Reading one more single keeps the invariant when the groups stay. -/
theorem CollectInv.extend {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (inv : CollectInv config checks state signatureBudget read groups count)
    (x : SingleAttestationPq) :
    CollectInv config checks state signatureBudget (read ++ [x]) groups count :=
  { inv with
    group := fun g mem => by
      obtain ⟨nonempty, witness, members⟩ := inv.group g mem
      exact ⟨nonempty, witness, fun m mm =>
        ⟨List.mem_append_left _ (members m mm).1, (members m mm).2⟩⟩ }

/-- The pairs held come from eligible read singles. -/
theorem CollectInv.admitted_subset {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (inv : CollectInv config checks state signatureBudget read groups count) :
    admittedPairs groups.toList ⊆ demandPairs config checks state read := by
  intro p mem
  simp only [admittedPairs, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨g, gMem, m, mMem, rfl⟩ := mem
  obtain ⟨-, -, members⟩ := inv.group g gMem
  exact mem_demandPairs.mpr ⟨m, (members m mMem).1, (members m mMem).2, rfl⟩

/-- The roots of the groups are roots of the demand of the read singles. -/
theorem CollectInv.roots_subset {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (inv : CollectInv config checks state signatureBudget read groups count) :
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

/-- An admission keeps the invariant and the pairs held.

It holds the pair of the single, unless the group cap rejects a new root. -/
theorem CollectInv.admit {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (inv : CollectInv config checks state signatureBudget read groups count)
    (notFull : count ≠ signatureBudget)
    {x : SingleAttestationPq} {r : Root}
    (eligible : collectCheck config checks state x = .ok (some r)) :
    CollectInv config checks state signatureBudget (read ++ [x])
      (collectAdmit (preset := preset) groups count x r).1
      (collectAdmit (preset := preset) groups count x r).2 ∧
    admittedPairs groups.toList ⊆
      admittedPairs (collectAdmit (preset := preset) groups count x r).1.toList ∧
    ((r, x.attesterIndex) ∈
        admittedPairs (collectAdmit (preset := preset) groups count x r).1.toList ∨
      groups.size = preset.MAX_ATTESTATIONS_PQ.toNat ∧ r ∉ groups.toList.map (·.1)) := by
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
    by_cases capped : groups.size = preset.MAX_ATTESTATIONS_PQ.toNat
    · simp only [capped, beq_self_eq_true, ↓reduceIte]
      exact ⟨inv.extend x, fun _ h => h, .inr ⟨trivial, noRoot⟩⟩
    have notCapped : (groups.size == preset.MAX_ATTESTATIONS_PQ.toNat) = false := by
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

/-- The members of the groups. -/
def groupMembers (groups : List CollectorGroup) : List SingleAttestationPq :=
  groups.flatMap (·.2.2)

/-- What the loop holds of its orbit count: the orbit singles among the members, within the cap. -/
def OrbitInv (state : BeaconState preset .pq) (groups : Array CollectorGroup) (orbitCount : Nat) :
    Prop :=
  ((groupMembers groups.toList).filter (isOrbitSingle state)).length = orbitCount ∧
    orbitCount ≤ preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat

/-- Adding a member to group `i` adds it to the members. -/
private theorem groupMembers_set_perm {l : List CollectorGroup} {i : Nat} (hi : i < l.length)
    (x : SingleAttestationPq) :
    (groupMembers (l.set i (l[i].1, l[i].2.1, x :: l[i].2.2))).Perm (x :: groupMembers l) := by
  have split : groupMembers l = groupMembers (l.take i) ++ l[i].2.2 ++
      groupMembers (l.drop (i + 1)) := by
    have whole := List.take_append_drop i l
    rw [← List.getElem_cons_drop hi] at whole
    conv_lhs => rw [← whole]
    simp only [groupMembers, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [split, List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hi)]
  simp only [groupMembers, List.flatMap_append, List.flatMap_cons, List.cons_append,
    List.append_assoc]
  exact List.perm_middle

/-- The loop starts with no orbit single. -/
theorem OrbitInv.start {state : BeaconState preset .pq} :
    OrbitInv state (#[] : Array CollectorGroup) 0 :=
  ⟨rfl, Nat.zero_le _⟩

/-- An admission keeps the orbit invariant, when the orbit cap does not skip the single. -/
theorem OrbitInv.admit {state : BeaconState preset .pq} {groups : Array CollectorGroup}
    {count orbitCount : Nat} (inv : OrbitInv state groups orbitCount) {x : SingleAttestationPq}
    {r : Root} {orbit : Bool} (read : collectOrbit state x = .ok orbit)
    (room :
      ¬(orbit = true ∧ orbitCount = preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)) :
    OrbitInv state (collectAdmitOrbit (preset := preset) groups count orbitCount x r orbit).1
      (collectAdmitOrbit (preset := preset) groups count orbitCount x r orbit).2.2 := by
  have single : isOrbitSingle state x = orbit := by simp [isOrbitSingle, read]
  -- A new member raises the orbit count by its orbit bit, within the cap.
  have grown : ∀ members : List SingleAttestationPq,
      members.Perm (x :: groupMembers groups.toList) →
      (members.filter (isOrbitSingle state)).length =
        (if orbit then orbitCount + 1 else orbitCount) ∧
      (if orbit then orbitCount + 1 else orbitCount) ≤
        preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
    intro members perm
    rw [(perm.filter _).length_eq, List.filter_cons, single]
    have bound := inv.2
    have counted := inv.1
    cases orbit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨counted, bound⟩
    · simp only [↓reduceIte, List.length_cons, true_and] at room ⊢
      omega
  unfold collectAdmitOrbit collectAdmit
  cases found : groups.findFinIdx? (fun g => g.fst == r) with
  | some i =>
    by_cases dup : (groups[i].2.2.any fun m => m.attesterIndex == x.attesterIndex) = true
    · simp only [dup, ↓reduceIte, Nat.sub_self, Nat.add_zero, ite_self]
      exact inv
    simp only [dup, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
    have iLt : i.val < groups.toList.length := by simp
    have perm := groupMembers_set_perm iLt x
    simp only [Array.getElem_toList] at perm
    have := grown _ perm
    simp only [OrbitInv, Array.toList_set]
    cases orbit <;> simpa using this
  | none =>
    by_cases capped : groups.size = preset.MAX_ATTESTATIONS_PQ.toNat
    · simp only [capped, beq_self_eq_true, ↓reduceIte, Nat.sub_self, Nat.add_zero,
        ite_self]
      exact inv
    have notCapped : (groups.size == preset.MAX_ATTESTATIONS_PQ.toNat) = false := by
      simpa using capped
    simp only [notCapped, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
    have perm : (groupMembers (groups.push (r, x.data, [x])).toList).Perm
        (x :: groupMembers groups.toList) := by
      simp only [groupMembers, Array.toList_push, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      exact List.perm_append_singleton _ _
    have := grown _ perm
    simp only [OrbitInv]
    cases orbit <;> simpa using this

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

/-- Coverage carries to one more single, when the pairs held grow.

That single, if eligible and inside `pre`, must be held. -/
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

/-- The members of the groups do not repeat: each member gives its pair, and the pairs do not. -/
theorem CollectInv.members_nodup {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (inv : CollectInv config checks state signatureBudget read groups count) :
    (groupMembers groups.toList).Nodup := by
  let rootOf : SingleAttestationPq → Root := fun m =>
    match collectCheck config checks state m with
    | .ok (some r) => r
    | _ => default
  have paired : (groupMembers groups.toList).map (fun m => (rootOf m, m.attesterIndex)) =
      admittedPairs groups.toList := by
    unfold groupMembers admittedPairs
    rw [List.map_flatMap]
    refine List.flatMap_congr fun g gIn => List.map_congr_left fun m mIn => ?_
    have eligible := ((inv.group g gIn).2.2 m mIn).2
    simp only [rootOf, eligible]
  have pairs := inv.pairs
  rw [← paired] at pairs
  exact pairs.of_map _

/-- The orbit cap skips no orbit single of a prefix with at most the orbit cap of orbit singles.

At the cap the members hold the cap of orbit singles, all read before it. -/
theorem orbit_skip_absurd {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat}
    {pre read : List SingleAttestationPq} {x : SingleAttestationPq}
    {groups : Array CollectorGroup} {count orbitCount : Nat}
    (inv : CollectInv config checks state signatureBudget read groups count)
    (orbitInv : OrbitInv state groups orbitCount)
    (orbitLimit : (pre.filter (isOrbitSingle state)).length ≤
      preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (within : read ++ [x] <+: pre) (orbit : collectOrbit state x = .ok true)
    (full : orbitCount = preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) : False := by
  classical
  -- The orbit members number the cap and lie among the orbit singles read.
  have sub : (groupMembers groups.toList).filter (isOrbitSingle state) ⊆
      read.filter (isOrbitSingle state) := by
    intro m mIn
    rw [List.mem_filter] at mIn ⊢
    refine ⟨?_, mIn.2⟩
    obtain ⟨g, gIn, mg⟩ := List.mem_flatMap.mp mIn.1
    exact ((inv.group g gIn).2.2 m mg).1
  have le := (inv.members_nodup.filter _).length_le_of_subset sub
  rw [orbitInv.1, full] at le
  -- The single itself is one more orbit single of the prefix.
  have more := ((within.filter (isOrbitSingle state)).length_le)
  have single : isOrbitSingle state x = true := by simp [isOrbitSingle, orbit]
  simp only [List.filter_append, List.filter_cons, single, ↓reduceIte, List.filter_nil,
    List.length_append, List.length_singleton] at more
  omega

/-- A successful loop ends in groups that keep the invariant over some prefix of the input.

When the eligible pairs of a prefix `pre` fit three limits, the groups hold the pair of each.

The limits are the signature budget, the group cap and the orbit cap.

The orbit limit counts the prefix's raw orbit singles, not its distinct eligible pairs.

Those are the pairs of the eligible singles of `pre`. -/
theorem collect_loop {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat}
    {pre suf : List SingleAttestationPq} {out : Array CollectorGroup × Nat × Nat}
    (looped : forIn (pre ++ suf) ((#[] : Array CollectorGroup), 0, 0)
      (collectBody config checks state signatureBudget) = .ok out)
    (signatures : (demandPairs config checks state pre).length ≤ signatureBudget)
    (groupLimit : ((demandPairs config checks state pre).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_PQ.toNat)
    (orbitLimit : (pre.filter (isOrbitSingle state)).length ≤
      preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    (∃ read, read <+: pre ++ suf ∧
      CollectInv config checks state signatureBudget read out.1 out.2.1) ∧
    OrbitInv state out.1 out.2.2 ∧
    ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
      (r, v.attesterIndex) ∈ admittedPairs out.1.toList := by
  -- The coverage of every single of `pre` when the signature budget stops the loop.
  have atStop : ∀ read groups count, read <+: pre ++ suf →
      CollectInv config checks state signatureBudget read groups count →
      CollectCov config checks state pre read groups →
      count = signatureBudget →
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
    (fun read st => read <+: pre ++ suf ∧
      CollectInv config checks state signatureBudget read st.1 st.2.1 ∧
      OrbitInv state st.1 st.2.2 ∧ CollectCov config checks state pre read st.1)
    (fun st => (∃ read, read <+: pre ++ suf ∧
        CollectInv config checks state signatureBudget read st.1 st.2.1) ∧
      OrbitInv state st.1 st.2.2 ∧
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        (r, v.attesterIndex) ∈ admittedPairs st.1.toList)
    ⟨List.nil_prefix, CollectInv.start, OrbitInv.start, start⟩ ?_ ?_ ?_ looped
  · rintro read x rest st st' split ⟨-, inv, orbitInv, cov⟩ stepped
    obtain ⟨groups, count, orbitCount⟩ := st
    have readPrefix : read ++ [x] <+: pre ++ suf := ⟨rest, by rw [split]; simp⟩
    rcases collectBody_ok stepped with ⟨-, stop⟩ | ⟨-, skipped, ⟨⟩⟩ |
      ⟨-, -, orbit, full, ⟨⟩⟩ | ⟨notFull, r, orbit, ok, orbitOk, room, ⟨⟩⟩
    · cases stop
    · refine ⟨readPrefix, inv.extend x, orbitInv, cov.step (fun _ h => h) fun _ r' ok' => ?_⟩
      rw [skipped] at ok'
      cases ok'
    · -- An orbit single of the prefix is never skipped at the orbit cap.
      refine ⟨readPrefix, inv.extend x, orbitInv, cov.step (fun _ h => h) fun within _ _ => ?_⟩
      exact (orbit_skip_absurd inv orbitInv orbitLimit within orbit full).elim
    · obtain ⟨inv', grows, admitted⟩ := inv.admit notFull ok
      refine ⟨readPrefix, inv', orbitInv.admit orbitOk room, cov.step grows fun within r' ok' => ?_⟩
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
  · rintro read x rest st st' split ⟨readPrefix, inv, orbitInv, cov⟩ stepped
    obtain ⟨groups, count, orbitCount⟩ := st
    rcases collectBody_ok stepped with ⟨full, ⟨⟩⟩ | ⟨_, _, stop⟩ | ⟨_, _, _, _, stop⟩ |
      ⟨_, _, _, _, _, _, stop⟩
    · exact ⟨⟨read, readPrefix, inv⟩, orbitInv,
        atStop read groups count readPrefix inv cov full⟩
    · cases stop
    · cases stop
    · cases stop
  · rintro ⟨groups, count, orbitCount⟩ ⟨readPrefix, inv, orbitInv, cov⟩
    exact ⟨⟨_, readPrefix, inv⟩, orbitInv, fun v vIn r ok =>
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
    -- The signatures in the order of their attesters' indices, one per element.
    let signatures := (ordered.map (·.signature)).toArray
    -- The bits fit the limit of an attestation, and the signatures fit theirs.
    if fits : bits.size ≤ maxAttesters preset .pq then
      if h : signatures.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat *
          preset.MAX_COMMITTEES_PER_SLOT.toNat then
        return {
          aggregationBits := { bits, bound := withinBound_forkLimit_same fits }
          data
          signature := AttestationSignature.ofXmss (Nat.le_refl _)
            { data := signatures, bound := h }
          committeeBits := fun _ =>
            { bits := Vector.ofFn fun i => committees.contains i.val.toUInt64 } }
      else throw (.tooManyBits members.length (maxAttesters preset .pq))
    else throw (.tooManyBits bits.size (maxAttesters preset .pq))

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

/-- An emitted attestation has the data of its group.

Its bits are those of its seats in the committees it reads.

Its signatures are those of its members, in order of index. -/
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
        ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).map
          (·.signature)).toArray := by
  simp only [emitGroup] at emitted
  obtain ⟨bits, looped, emitted⟩ := bind_ok_iff.mp emitted
  obtain ⟨committees, reads, rfl⟩ := committees_loop looped
  -- The bits fit, then the signatures fit; otherwise the emission fails.
  split at emitted
  · split at emitted
    · simp only [pure, Except.pure, Except.ok.injEq] at emitted
      subst emitted
      exact ⟨committees, reads, rfl, by simp, rfl, rfl⟩
    · cases emitted
  · cases emitted

/-! ## Distinct seats -/

/-- A beacon committee has no repeated member.

This is `getBeaconCommittee_nodup` of `Proofs/Accessors.lean`, which is private there.

Its index must be below the count of its slot, and the registry must stay within its limit.

The bounds of its epoch must fit in 64 bits. -/
private theorem committee_nodup {state : BeaconState preset .pq}
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) {slot : Slot} {index : CommitteeIndex}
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
    simpa [List.Nodup] using (getActiveValidatorIndices_sorted within nodup _).imp UInt64.ne_of_lt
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
  -- An empty committee has no repeat, and a nonempty one read the shuffle.
  rcases Nat.eq_zero_or_pos committee.size with empty | nonempty
  · simp [Array.size_eq_zero_iff.mp empty]
  have small := le_of_computeCommittee committeeOk nonempty
  have rounds := shuffleRoundCount_le_of_computeCommittee committeeOk nonempty
  rw [computeCommittee_eq positionLt small rounds countFits, Except.ok.injEq] at committeeOk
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
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {slot : Slot} {indices : List CommitteeIndex} (distinct : indices.Nodup)
    (below : ∀ i ∈ indices, i < getCommitteeCountPerSlot state (computeEpochAtSlot preset slot))
    {committees : List (Array ValidatorIndex)}
    (reads : List.Forall₂ (fun i c => getBeaconCommittee state slot i = .ok c) indices
      committees) :
    (groupSeats committees).Nodup := by
  have fits := (committeeCount_fits (computeEpochAtSlot preset slot) nodup inRange room).2
  induction reads with
  | nil => exact List.nodup_nil
  | @cons i c is cs read rest ih =>
    have tailDistinct := (List.nodup_cons.mp distinct)
    rw [groupSeats, List.flatMap_cons, List.nodup_append]
    refine ⟨committee_nodup within nodup (below i (List.mem_cons_self ..)) fits read,
      ih tailDistinct.2 (fun j mem => below j (List.mem_cons_of_mem _ mem)), ?_⟩
    intro v vIn w wIn same
    subst same
    obtain ⟨c', cIn, vIn'⟩ := List.mem_flatMap.mp wIn
    -- The committee that holds `v` again is read at an index of the tail.
    obtain ⟨j, jIn, read'⟩ := exists_of_mem_forall₂ rest cIn
    have same := (eq_of_mem_getBeaconCommittee within nodup rfl (below i (List.mem_cons_self ..))
      (below j (List.mem_cons_of_mem _ jIn)) fits read read' (Array.mem_toList_iff.mp vIn)
      (Array.mem_toList_iff.mp vIn')).2
    exact tailDistinct.1 (same ▸ jIn)

/-- The collector fails when the slashings' signatures exceed the signature cap.

Otherwise it is its loop at the signature budget they leave, then the emission of each group. -/
theorem computeBlockAttestations_eq {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)} :
    computeBlockAttestations config checks state singles attesterSlashings =
      if slashingSignatureCount attesterSlashings ≤
          preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat then
        (forIn singles ((#[] : Array CollectorGroup), 0, 0) (collectBody config checks state
          (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
            slashingSignatureCount attesterSlashings))) >>=
          fun r => r.1.mapM (emitGroup state)
      else .error (.arith (.underflow preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK
        (slashingSignatureCount attesterSlashings).toUInt64)) := by
  by_cases fits : slashingSignatureCount attesterSlashings ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
  · have notOver : ¬preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat <
        slashingSignatureCount attesterSlashings := Nat.not_lt.mpr fits
    rw [ite_eq_left fits]
    unfold computeBlockAttestations
    simp only [notOver, ↓reduceIte]
    rfl
  · have over : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat <
        slashingSignatureCount attesterSlashings := Nat.lt_of_not_le fits
    rw [ite_eq_right fits]
    unfold computeBlockAttestations
    simp only [over, ↓reduceIte]
    rfl

/-- The collector on one single whose data fails the data checks returns no attestation.

It raises no error: the slashings carry no signature, and the loop skips the single.

With `singleDataIncludable_genesis_one` this is the empty result of `genesis_slot_payload_present`.
-/
theorem computeBlockAttestations_single_of_not_includable {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset .pq} {s : SingleAttestationPq}
    (positive : 0 < preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (skip : singleDataIncludable state s.data = .ok false) :
    computeBlockAttestations config checks state [s] [] = .ok #[] := by
  rw [computeBlockAttestations_eq, slashingSignatureCount_nil, ite_eq_left (Nat.zero_le _)]
  have room : (0 : Nat) ≠ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat - 0 := by omega
  simp only [List.forIn_cons, List.forIn_nil, collectBody_of_not_includable room skip, bind,
    Except.bind, pure, Except.pure]
  rewrite [Array.mapM_eq_mapM_toList, Array.toList_empty, List.mapM_nil]
  rfl

/-- The collector fails with an underflow when the slashings' signatures exceed the cap. -/
theorem computeBlockAttestations_eq_error_of_lt {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    (over : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat <
      slashingSignatureCount attesterSlashings) :
    computeBlockAttestations config checks state singles attesterSlashings =
      .error (.arith (.underflow preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK
        (slashingSignatureCount attesterSlashings).toUInt64)) := by
  rw [computeBlockAttestations_eq, ite_eq_right (Nat.not_le.mpr over)]

/-! ## The collector -/

/-- A successful run of the collector has slashings whose signatures are within the cap. -/
theorem slashingSignatureCount_le_of_computeBlockAttestations {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset .pq}
    {singles : List SingleAttestationPq} {attesterSlashings : List (AttesterSlashing preset .pq)}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles attesterSlashings = .ok out) :
    slashingSignatureCount attesterSlashings ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  by_contra over
  rw [computeBlockAttestations_eq, ite_eq_right over] at computed
  cases computed

/-- An attester read from the registry holds the XMSS key of its index. -/
private theorem getValidatorXmssPubkey_of_getValidator {state : BeaconState preset fork}
    {heze : .hegota ≤ fork} {index : ValidatorIndex} {attester : Validator}
    (found : getValidator state index = .ok attester) :
    getValidatorXmssPubkey state heze index = attester.xmssPubkey := by
  rw [getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found]

/-- The registry holds the record of an eligible single's attester. -/
private theorem collectCheck_found {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq} {r : Root}
    (eligible : collectCheck config checks state s = .ok (some r)) :
    ∃ attester, getValidator state s.attesterIndex = .ok attester := by
  cases found : getValidator state s.attesterIndex with
  | ok attester => exact ⟨attester, rfl⟩
  | error e =>
    exfalso
    unfold collectCheck at eligible
    simp only [Except.mapError, bind, Except.bind, pure, Except.pure, found] at eligible
    repeat' (first | (split at eligible) | (cases eligible))

/-- Each item of a list whose checks each pass passes the check of all of them. -/
private theorem allM_ok_true_of_forall {ε α : Type} {check : α → Except ε Bool} :
    ∀ {items : List α}, (∀ item ∈ items, check item = .ok true) → items.allM check = .ok true
  | [], _ => by rw [List.allM_nil]; rfl
  | first :: rest, each => by
    rw [List.allM_cons, each first List.mem_cons_self]
    exact allM_ok_true_of_forall fun item mem => each item (List.mem_cons_of_mem _ mem)

/-- An eligible single has a committee index below the count of its slot.

Its committee holds its attester.

It has a domain and a signing root, at which its signature verifies.

Its data has a root. -/
theorem collectCheck_some {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq} {r : Root}
    (eligible : collectCheck config checks state s = .ok (some r)) :
    s.committeeIndex < getCommitteeCountPerSlot state (computeEpochAtSlot preset s.data.slot) ∧
    (∃ committee, getBeaconCommittee state s.data.slot s.committeeIndex = .ok committee ∧
      s.attesterIndex ∈ committee) ∧
    (∃ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) = .ok domain ∧
      computeSigningRoot s.data domain = .ok root ∧
      checks.xmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex)
        (pqSigningMessage root)
        s.signature = true) ∧
    SszType.hashTreeRoot s.data = .ok r := by
  unfold collectCheck at eligible
  cases includableOk : singleDataIncludable state s.data with
  | error e => simp [includableOk, bind, Except.bind] at eligible
  | ok includable =>
  simp only [includableOk, bind, Except.bind] at eligible
  cases includable
  · simp [pure, Except.pure] at eligible
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at eligible
  -- The count is read at the target epoch, which is the epoch of the slot.
  rw [← (singleDataIncludable_eq_true includableOk).slotEpoch]
  cases perSlotOk : getCommitteeCountPerSlotChecked state s.data.target.epoch with
  | error e => simp [perSlotOk, Except.mapError] at eligible
  | ok perSlot =>
  obtain rfl := getCommitteeCountPerSlotChecked_ok perSlotOk
  simp only [perSlotOk, Except.mapError] at eligible
  by_cases outside : s.committeeIndex ≥ getCommitteeCountPerSlot state s.data.target.epoch
  · simp [outside, pure, Except.pure] at eligible
  simp only [outside, ↓reduceIte] at eligible
  refine ⟨UInt64.not_le.mp outside, ?_⟩
  cases committeeOk : getBeaconCommittee state s.data.slot s.committeeIndex with
  | error e => simp [committeeOk] at eligible
  | ok committee =>
  simp only [committeeOk] at eligible
  by_cases absent : (!committee.contains s.attesterIndex) = true
  · simp only [absent, ↓reduceIte, pure, Except.pure] at eligible
    cases eligible
  simp only [absent, Bool.false_eq_true, ↓reduceIte] at eligible
  cases domainOk : getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) with
  | error e => simp [domainOk] at eligible
  | ok domain =>
  simp only [domainOk] at eligible
  cases found : getValidator state s.attesterIndex with
  | error e => simp [found] at eligible
  | ok attester =>
  simp only [found] at eligible
  rw [getValidatorXmssPubkey_of_getValidator found]
  cases rootOk : computeSigningRoot s.data domain with
  | error e => simp [rootOk] at eligible
  | ok root =>
  simp only [rootOk] at eligible
  by_cases bad : (!checks.xmssVerify attester.xmssPubkey (pqSigningMessage root)
      s.signature) = true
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

/-- The data of an eligible single passes the data checks. -/
theorem collectCheck_includable {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq} {r : Root}
    (eligible : collectCheck config checks state s = .ok (some r)) :
    IncludableData state s.data := by
  unfold collectCheck at eligible
  cases includableOk : singleDataIncludable state s.data with
  | error e => simp [includableOk, bind, Except.bind] at eligible
  | ok includable =>
    cases includable
    · simp [includableOk, bind, Except.bind, pure, Except.pure] at eligible
    · exact singleDataIncludable_eq_true includableOk

/-- The orbit read of a single succeeds when its checks find it eligible.

The checks count the committees of the single's target epoch, the epoch of its slot.

That count reads the attesting set of the epoch. -/
theorem collectOrbit_ok_of_collectCheck {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq} {r : Root}
    (checked : collectCheck config checks state s = .ok (some r)) :
    ∃ orbit, collectOrbit state s = .ok orbit := by
  -- An eligible single passes the data checks, so its target epoch is the epoch of its slot.
  have slotEpoch := (collectCheck_includable checked).slotEpoch
  unfold collectCheck at checked
  cases includableOk : singleDataIncludable state s.data with
  | error e => simp [includableOk, bind, Except.bind] at checked
  | ok includable =>
  cases includable
  · simp [includableOk, bind, Except.bind, pure, Except.pure] at checked
  simp only [includableOk, bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    at checked
  -- The checks then read the count of committees, so that read succeeds.
  obtain ⟨count, counted⟩ : ∃ count, getCommitteeCountPerSlotChecked state
      (computeEpochAtSlot preset s.data.slot) = .ok count := by
    rw [← slotEpoch]
    cases h : getCommitteeCountPerSlotChecked state s.data.target.epoch with
    | error e => simp [h, Except.mapError] at checked
    | ok n => exact ⟨n, rfl⟩
  -- From PQ the count reads the attesting set of the epoch.
  cases setOk : getAttestingSet state (by decide) (computeEpochAtSlot preset s.data.slot) with
  | error e =>
    simp [getCommitteeCountPerSlotChecked, getActiveValidatorIndicesChecked, setOk,
      bind, Except.bind] at counted
  | ok set =>
    exact ⟨set.orbit.data.contains s.attesterIndex, by
      simp [collectOrbit, setOk, Except.mapError, bind, Except.bind, pure, Except.pure]⟩

/-- A step of the loop succeeds when every read of the checks of its single succeeds. -/
theorem collectBody_exists_ok {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq}
    (reads : ∃ result, collectCheck config checks state s = .ok result)
    (signatureBudget : Nat) (acc : Array CollectorGroup × Nat × Nat) :
    ∃ step, collectBody config checks state signatureBudget s acc = .ok step := by
  obtain ⟨result, checked⟩ := reads
  obtain ⟨groups, count, orbitCount⟩ := acc
  unfold collectBody
  unfold collectCheck at checked
  by_cases full : (count == signatureBudget) = true
  · exact ⟨_, by simp only [full, ↓reduceIte]; rfl⟩
  simp only [full, Bool.false_eq_true, ↓reduceIte]
  cases includableOk : singleDataIncludable state s.data with
  | error e => simp [includableOk, bind, Except.bind] at checked
  | ok includable =>
  simp only [includableOk, bind, Except.bind] at checked ⊢
  cases includable
  · exact ⟨_, by simp only [Bool.not_false, ↓reduceIte]; rfl⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at checked ⊢
  have slotEpoch := (singleDataIncludable_eq_true includableOk).slotEpoch
  cases perSlotOk : getCommitteeCountPerSlotChecked state s.data.target.epoch with
  | error e => simp [perSlotOk, Except.mapError] at checked
  | ok perSlot =>
  -- From PQ the count reads the attesting set of the epoch, which the orbit read takes.
  obtain ⟨set, setOk⟩ : ∃ set, getAttestingSet state (by decide) s.data.target.epoch = .ok set := by
    cases h : getAttestingSet state (by decide) s.data.target.epoch with
    | error e =>
      simp [getCommitteeCountPerSlotChecked, getActiveValidatorIndicesChecked, h,
        bind, Except.bind] at perSlotOk
    | ok set => exact ⟨set, rfl⟩
  simp only [perSlotOk, Except.mapError] at checked ⊢
  by_cases outside : s.committeeIndex ≥ perSlot
  · exact ⟨_, by simp only [outside, ↓reduceIte]; rfl⟩
  simp only [outside, ↓reduceIte] at checked ⊢
  cases committeeOk : getBeaconCommittee state s.data.slot s.committeeIndex with
  | error e => simp [committeeOk] at checked
  | ok committee =>
  simp only [committeeOk] at checked ⊢
  by_cases absent : (!committee.contains s.attesterIndex) = true
  · exact ⟨_, by simp only [absent, ↓reduceIte]; rfl⟩
  simp only [absent, Bool.false_eq_true, ↓reduceIte] at checked ⊢
  cases domainOk : getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) with
  | error e => simp [domainOk] at checked
  | ok domain =>
  simp only [domainOk] at checked ⊢
  cases found : getValidator state s.attesterIndex with
  | error e => simp [found] at checked
  | ok attester =>
  simp only [found] at checked ⊢
  cases rootOk : computeSigningRoot s.data domain with
  | error e => simp [rootOk] at checked
  | ok root =>
  simp only [rootOk] at checked ⊢
  by_cases bad : (!checks.xmssVerify attester.xmssPubkey (pqSigningMessage root)
      s.signature) = true
  · exact ⟨_, by simp only [bad, ↓reduceIte]; rfl⟩
  simp only [bad, Bool.false_eq_true, ↓reduceIte] at checked ⊢
  rw [← slotEpoch, setOk]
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
    {state : BeaconState preset .pq} {signatureBudget : Nat}
    {singles read : List SingleAttestationPq}
    {groups : Array CollectorGroup} {count : Nat}
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (sameData : SameDataAtRoot config checks state singles) (readIn : read ⊆ singles)
    (inv : CollectInv config checks state signatureBudget read groups count) {g : CollectorGroup}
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
  · refine groupSeats_nodup within nodup inRange room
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

Each group has ordered members, which are eligible singles of the input with the data of the group.

It has the committees that the emission reads, and distinct seats that hold every member.

It has the bits of those seats, and the signatures of its members in order of index.

The registry must stay within its limit, with room for the committees of an epoch.

Eligible singles with one data root must have one data. -/
theorem computeBlockAttestations_covers {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {pre suf : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {out : Array (Attestation preset .pq)}
    (computed :
      computeBlockAttestations config checks state (pre ++ suf) attesterSlashings = .ok out)
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The eligible pairs of the prefix, with earlier competition, fit both caps.
    --
    -- The signatures of the slashings count toward the signature cap.
    (signatures : (demandPairs config checks state pre).length +
      slashingSignatureCount attesterSlashings ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (groupLimit : ((demandPairs config checks state pre).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_PQ.toNat)
    -- At most the orbit cap of the prefix's singles are orbit singles.
    --
    -- It counts raw singles, not distinct eligible pairs.
    (orbitLimit : (pre.filter (isOrbitSingle state)).length ≤
      preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (sameData : SameDataAtRoot config checks state (pre ++ suf)) :
    ∃ groups, CollectedGroups config checks state (pre ++ suf) attesterSlashings groups out ∧
      ∀ v ∈ pre, ∀ r, collectCheck config checks state v = .ok (some r) →
        ∃ g ∈ groups, g.1 = v.data ∧ ∃ m ∈ g.2, m.attesterIndex = v.attesterIndex := by
  have fits : slashingSignatureCount attesterSlashings ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat :=
    Nat.le_of_add_left_le signatures
  rw [computeBlockAttestations_eq, ite_eq_left fits, bind_ok_iff] at computed
  obtain ⟨st, looped, emitted⟩ := computed
  obtain ⟨⟨read, readPrefix, inv⟩, orbitInv, cov⟩ :=
    collect_loop looped (by omega) groupLimit orbitLimit
  have emits := forall₂_of_array_mapM emitted
  refine ⟨st.1.toList.map fun g => (g.2.1, g.2.2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using inv.sized
  · -- The pairs held are within the budget, so with the slashings they are within the cap.
    have capped := inv.capped
    rw [← inv.counted] at capped
    have total : (admittedPairs st.1.toList).length +
        slashingSignatureCount attesterSlashings ≤
          preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
      omega
    simpa [admittedPairs, List.length_flatMap, Function.comp_def] using total
  · rw [List.forall₂_map_left_iff]
    exact forall₂_imp_mem emits fun g gIn a emitted =>
      collectedGroup_of_inv within nodup inRange room sameData readPrefix.subset inv gIn emitted
  · -- The orbit singles among the members are the orbit count, within the orbit cap.
    have counted := orbitInv.1
    rw [groupMembers, List.filter_flatMap, List.length_flatMap] at counted
    simpa [List.map_map, Function.comp_def, counted] using orbitInv.2
  · intro v vIn r eligible
    have held := cov v vIn r eligible
    simp only [admittedPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at held
    obtain ⟨g, gIn, m, mIn, sameRoot, sameIndex⟩ := held
    obtain ⟨-, ⟨w, wIn, wData⟩, members⟩ := inv.group g gIn
    refine ⟨(g.2.1, g.2.2), List.mem_map.mpr ⟨g, gIn, rfl⟩, ?_, m, mIn, sameIndex⟩
    rw [← wData]
    exact sameData w (readPrefix.subset (members w wIn).1) v (List.mem_append_left _ vIn) r
      (sameRoot ▸ (members w wIn).2) eligible

/-! ## The cover by core and orbit demand -/

/-- The eligible pairs of the core singles of a list: those the orbit read does not mark. -/
def coreDemand (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (singles : List SingleAttestationPq) : List (Root × ValidatorIndex) :=
  demandPairs config checks state (singles.filter fun s => !isOrbitSingle state s)

/-- The eligible pairs of the orbit singles of a list. -/
def orbitDemand (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (singles : List SingleAttestationPq) : List (Root × ValidatorIndex) :=
  demandPairs config checks state (singles.filter (isOrbitSingle state))

/-- Two singles with one data and one attester have the same orbit read. -/
theorem isOrbitSingle_congr {state : BeaconState preset .pq} {a b : SingleAttestationPq}
    (data : a.data = b.data) (attester : a.attesterIndex = b.attesterIndex) :
    isOrbitSingle state a = isOrbitSingle state b := by
  unfold isOrbitSingle collectOrbit
  rw [data, attester]

/-- The demand of a sublist lies in the demand of the list. -/
private theorem demandPairs_subset_of_sublist {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {small large : List SingleAttestationPq}
    (within : small.Sublist large) :
    demandPairs config checks state small ⊆ demandPairs config checks state large := by
  intro p mem
  obtain ⟨s, sIn, ok, same⟩ := mem_demandPairs.mp mem
  exact mem_demandPairs.mpr ⟨s, within.subset sIn, ok, same⟩

/-- A pair of the core demand is in no orbit pair of the same list's singles.

That is, eligible singles with one root and one attester have one data, so one orbit read. -/
private theorem not_orbit_of_coreDemand {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    (sameData : SameDataAtRoot config checks state singles) {p : Root × ValidatorIndex}
    (core : p ∈ coreDemand config checks state singles) {m : SingleAttestationPq}
    (mIn : m ∈ singles) (ok : collectCheck config checks state m = .ok (some p.1))
    (attester : m.attesterIndex = p.2) : isOrbitSingle state m = false := by
  obtain ⟨a, aIn, aOk, aSame⟩ := mem_demandPairs.mp core
  have aCore := (List.mem_filter.mp aIn).2
  rw [Bool.not_eq_true'] at aCore
  rw [isOrbitSingle_congr (sameData m mIn a (List.mem_of_mem_filter aIn) p.1 ok aOk)
    (attester.trans aSame.symm)]
  exact aCore

/-- The core and orbit demand of a list are no more than its demand. -/
theorem coreDemand_add_orbitDemand_le {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    (sameData : SameDataAtRoot config checks state singles) :
    (coreDemand config checks state singles).length +
        (orbitDemand config checks state singles).length ≤
      (demandPairs config checks state singles).length := by
  rw [← List.length_append]
  refine length_le_of_subset ?_ (List.nodup_dedup _) ?_
  · refine List.nodup_append.mpr ⟨List.nodup_dedup _, List.nodup_dedup _, ?_⟩
    intro p core q orbit same
    subst same
    obtain ⟨b, bIn, bOk, bSame⟩ := mem_demandPairs.mp orbit
    have bOrbit := (List.mem_filter.mp bIn).2
    rw [not_orbit_of_coreDemand sameData core (List.mem_of_mem_filter bIn) bOk bSame] at bOrbit
    cases bOrbit
  · intro p mem
    rcases List.mem_append.mp mem with core | orbit
    · exact demandPairs_subset_of_sublist (List.filter_sublist) core
    · exact demandPairs_subset_of_sublist (List.filter_sublist) orbit

/-- The orbit members of the groups, as pairs of root and attester. -/
def orbitPairs (state : BeaconState preset .pq) (groups : List CollectorGroup) :
    List (Root × ValidatorIndex) :=
  groups.flatMap fun g => (g.2.2.filter (isOrbitSingle state)).map fun m => (g.1, m.attesterIndex)

/-- The orbit pairs of the groups are a sublist of their pairs. -/
private theorem orbitPairs_sublist (state : BeaconState preset .pq) (groups : List CollectorGroup) :
    (orbitPairs state groups).Sublist (admittedPairs groups) := by
  induction groups with
  | nil => exact List.Sublist.slnil
  | cons g rest ih =>
    simp only [orbitPairs, admittedPairs, List.flatMap_cons] at ih ⊢
    exact ((List.filter_sublist).map _).append ih

/-- The orbit pairs of the groups number their orbit members. -/
private theorem orbitPairs_length (state : BeaconState preset .pq) (groups : List CollectorGroup) :
    (orbitPairs state groups).length =
      ((groupMembers groups).filter (isOrbitSingle state)).length := by
  simp [orbitPairs, groupMembers, List.filter_flatMap, List.length_flatMap]

/-- What the loop holds of a prefix while it reads inside it.

Each eligible single read is held, or is an orbit single and the orbit count is at the cap. -/
def CovOrbit (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (read : List SingleAttestationPq) (st : Array CollectorGroup × Nat × Nat) : Prop :=
  ∀ v ∈ read, ∀ r, collectCheck config checks state v = .ok (some r) →
    (r, v.attesterIndex) ∈ admittedPairs st.1.toList ∨
      (isOrbitSingle state v = true ∧
        st.2.2 = preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)

/-- The pairs of a prefix's demand that the groups hold: at least the cap of the bound. -/
def CoverGood (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (signatureBudget : Nat) (pre : List SingleAttestationPq)
    (st : Array CollectorGroup × Nat × Nat) : Prop :=
  min signatureBudget ((coreDemand config checks state pre).length +
      min preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
        (orbitDemand config checks state pre).length) ≤
    ((admittedPairs st.1.toList).filter (· ∈ demandPairs config checks state pre)).length

/-- Growing groups keep the bound. -/
private theorem CoverGood.grow {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {pre : List SingleAttestationPq}
    {st st' : Array CollectorGroup × Nat × Nat}
    (good : CoverGood config checks state signatureBudget pre st)
    (nodup : (admittedPairs st.1.toList).Nodup) (nodup' : (admittedPairs st'.1.toList).Nodup)
    (grows : admittedPairs st.1.toList ⊆ admittedPairs st'.1.toList) :
    CoverGood config checks state signatureBudget pre st' := by
  refine good.trans (length_le_of_subset (nodup.filter _) (nodup'.filter _) fun p mem => ?_)
  rw [List.mem_filter] at mem ⊢
  exact ⟨grows mem.1, mem.2⟩

/-- The bound, once the loop has read the whole prefix and covers it up to the orbit cap. -/
private theorem coverGood_of_cov {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat}
    {pre suf : List SingleAttestationPq} {groups : Array CollectorGroup} {count orbitCount : Nat}
    (sameData : SameDataAtRoot config checks state (pre ++ suf))
    (inv : CollectInv config checks state signatureBudget pre groups count)
    (orbitInv : OrbitInv state groups orbitCount)
    (cov : CovOrbit config checks state pre (groups, count, orbitCount)) :
    CoverGood config checks state signatureBudget pre (groups, count, orbitCount) := by
  have samePre : SameDataAtRoot config checks state pre := fun a aIn b bIn =>
    sameData a (List.mem_append_left _ aIn) b (List.mem_append_left _ bIn)
  -- The groups hold only pairs of the prefix, so the filter keeps them all.
  have kept : (admittedPairs groups.toList).filter (· ∈ demandPairs config checks state pre) =
      admittedPairs groups.toList :=
    List.filter_eq_self.mpr fun p mem => by simpa using inv.admitted_subset mem
  unfold CoverGood
  rw [kept]
  refine Nat.le_trans (Nat.min_le_right _ _) ?_
  -- The core pairs of the prefix are all held.
  have coreHeld : coreDemand config checks state pre ⊆ admittedPairs groups.toList := by
    intro p core
    obtain ⟨a, aIn, aOk, aSame⟩ := mem_demandPairs.mp core
    have aCore := (List.mem_filter.mp aIn).2
    rcases cov a (List.mem_of_mem_filter aIn) p.1 aOk with held | ⟨orbit, -⟩
    · rw [aSame] at held
      exact held
    · rw [orbit] at aCore
      cases aCore
  by_cases full : orbitCount = preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
  · -- At the orbit cap, the orbit members hold the cap of other pairs.
    have orbitHeld : orbitPairs state groups.toList ⊆ admittedPairs groups.toList :=
      (orbitPairs_sublist state _).subset
    have orbitNodup := inv.pairs.sublist (orbitPairs_sublist state groups.toList)
    have disjoint :
        ∀ p ∈ coreDemand config checks state pre, p ∉ orbitPairs state groups.toList := by
      intro p core orbit
      simp only [orbitPairs, List.mem_flatMap, List.mem_map, List.mem_filter] at orbit
      obtain ⟨g, gIn, m, ⟨mIn, mOrbit⟩, rfl⟩ := orbit
      have member := (inv.group g gIn).2.2 m mIn
      rw [not_orbit_of_coreDemand samePre core member.1 member.2 rfl] at mOrbit
      cases mOrbit
    have total := length_le_of_subset
      (List.nodup_append.mpr ⟨List.nodup_dedup _, orbitNodup,
        fun p pIn q qIn same => disjoint p pIn (same ▸ qIn)⟩) inv.pairs
      (fun p mem => (List.mem_append.mp mem).elim (coreHeld ·) (orbitHeld ·))
    rw [List.length_append, orbitPairs_length, orbitInv.1, full] at total
    have := Nat.min_le_left preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
      (orbitDemand config checks state pre).length
    simp only [coreDemand, demandPairs] at total ⊢
    omega
  · -- Below the orbit cap every eligible single of the prefix is held.
    have allHeld : demandPairs config checks state pre ⊆ admittedPairs groups.toList := by
      intro p mem
      obtain ⟨a, aIn, aOk, aSame⟩ := mem_demandPairs.mp mem
      rcases cov a aIn p.1 aOk with held | ⟨-, atCap⟩
      · rw [aSame] at held
        exact held
      · exact absurd atCap full
    have total := (coreDemand_add_orbitDemand_le samePre).trans
      (length_le_of_subset (List.nodup_dedup _) inv.pairs allHeld)
    have := Nat.min_le_right preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
      (orbitDemand config checks state pre).length
    omega

/-- A successful loop holds, of a prefix's demand, the cap of the core and capped orbit demand.

That is `min(budget, |core demand| + min(orbit cap, |orbit demand|))` pairs of the prefix's demand.

It needs the prefix's roots to fit the group cap, and one data for each root. -/
theorem collect_loop_demand {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat}
    {pre suf : List SingleAttestationPq} {out : Array CollectorGroup × Nat × Nat}
    (looped : forIn (pre ++ suf) ((#[] : Array CollectorGroup), 0, 0)
      (collectBody config checks state signatureBudget) = .ok out)
    (groupLimit : ((demandPairs config checks state pre).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_PQ.toNat)
    (sameData : SameDataAtRoot config checks state (pre ++ suf)) :
    (∃ read, read <+: pre ++ suf ∧
      CollectInv config checks state signatureBudget read out.1 out.2.1) ∧
    OrbitInv state out.1 out.2.2 ∧ CoverGood config checks state signatureBudget pre out := by
  have start : pre <+: [] → CoverGood config checks state signatureBudget pre
      ((#[] : Array CollectorGroup), 0, 0) := by
    intro empty
    rw [List.prefix_nil.mp empty]
    simp [CoverGood, coreDemand, orbitDemand, demandPairs]
  refine forIn_ok_invariant
    (fun read st => read <+: pre ++ suf ∧
      CollectInv config checks state signatureBudget read st.1 st.2.1 ∧
      OrbitInv state st.1 st.2.2 ∧
      (read <+: pre → CovOrbit config checks state read st) ∧
      (pre <+: read → CoverGood config checks state signatureBudget pre st))
    (fun st => (∃ read, read <+: pre ++ suf ∧
        CollectInv config checks state signatureBudget read st.1 st.2.1) ∧
      OrbitInv state st.1 st.2.2 ∧ CoverGood config checks state signatureBudget pre st)
    ⟨List.nil_prefix, CollectInv.start, OrbitInv.start,
      fun _ v vIn => absurd vIn List.not_mem_nil, start⟩ ?_ ?_ ?_ looped
  · rintro read x rest st st' split ⟨-, inv, orbitInv, cov, good⟩ stepped
    obtain ⟨groups, count, orbitCount⟩ := st
    have readPrefix : read ++ [x] <+: pre ++ suf := ⟨rest, by rw [split]; simp⟩
    have earlier : read ++ [x] <+: pre → read <+: pre :=
      fun within => (List.prefix_append read [x]).trans within
    -- From `read ++ [x]` inside the prefix, the coverage, then the bound at the prefix's end.
    have finish : ∀ (st' : Array CollectorGroup × Nat × Nat) (read' : List SingleAttestationPq),
        read' = read ++ [x] →
        CollectInv config checks state signatureBudget read' st'.1 st'.2.1 →
        OrbitInv state st'.1 st'.2.2 →
        admittedPairs groups.toList ⊆ admittedPairs st'.1.toList →
        (read' <+: pre → CovOrbit config checks state read' st') →
        read' <+: pre ++ suf ∧
          CollectInv config checks state signatureBudget read' st'.1 st'.2.1 ∧
          OrbitInv state st'.1 st'.2.2 ∧
          (read' <+: pre → CovOrbit config checks state read' st') ∧
          (pre <+: read' → CoverGood config checks state signatureBudget pre st') := by
      rintro ⟨groups', count', orbitCount'⟩ read' rfl inv' orbitInv' grows covNew
      refine ⟨readPrefix, inv', orbitInv', covNew, fun past => ?_⟩
      rcases List.prefix_concat_iff.mp past with same | before
      · subst same
        exact coverGood_of_cov sameData inv' orbitInv' (covNew (List.prefix_refl _))
      · exact (good before).grow inv.pairs inv'.pairs grows
    rcases collectBody_ok stepped with ⟨-, stop⟩ | ⟨-, skipped, ⟨⟩⟩ |
      ⟨-, -, orbit, full, ⟨⟩⟩ | ⟨notFull, r, orbit, ok, orbitOk, room, ⟨⟩⟩
    · cases stop
    · refine finish _ _ rfl (inv.extend x) orbitInv (fun _ h => h) fun within v vIn r' ok' => ?_
      rcases List.mem_append.mp vIn with old | new
      · exact cov (earlier within) v old r' ok'
      · rw [List.mem_singleton] at new
        subst new
        rw [skipped] at ok'
        cases ok'
    · refine finish _ _ rfl (inv.extend x) orbitInv (fun _ h => h) fun within v vIn r' ok' => ?_
      rcases List.mem_append.mp vIn with old | new
      · exact cov (earlier within) v old r' ok'
      · rw [List.mem_singleton] at new
        subst new
        exact .inr ⟨by simp [isOrbitSingle, orbit], full⟩
    · obtain ⟨inv', grows, admitted⟩ := inv.admit notFull ok
      -- The orbit count stays at the cap once there, since the cap skips every orbit single.
      have orbitKept : orbitCount = preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat →
          (collectAdmitOrbit (preset := preset) groups count orbitCount x r orbit).2.2 =
            orbitCount := by
        intro atCap
        cases orbit
        · rfl
        · exact absurd ⟨rfl, atCap⟩ room
      refine finish _ _ rfl inv' (orbitInv.admit orbitOk room) grows
        fun within v vIn r' ok' => ?_
      rcases List.mem_append.mp vIn with old | new
      · rcases cov (earlier within) v old r' ok' with held | ⟨isOrbit, atCap⟩
        · exact .inl (grows held)
        · exact .inr ⟨isOrbit, (orbitKept atCap).trans atCap⟩
      · rw [List.mem_singleton] at new
        subst new
        rw [ok] at ok'
        cases ok'
        rcases admitted with held | ⟨capped, noRoot⟩
        · exact .inl held
        -- The group cap rejects only a root beyond the roots of the prefix.
        exfalso
        have lt := length_lt_of_subset inv.roots (List.nodup_dedup _)
          (fun a mem' => by
            have mem := inv.roots_subset mem'
            rw [List.mem_dedup] at mem ⊢
            obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp mem
            exact List.mem_map.mpr ⟨p, demandPairs_subset_of_prefix (earlier within) pIn, rfl⟩)
          (List.mem_dedup.mpr (List.mem_map.mpr ⟨(r, v.attesterIndex),
            mem_demandPairs.mpr ⟨v, within.subset (by simp), ok, rfl⟩, rfl⟩)) noRoot
        rw [List.length_map, Array.length_toList, capped] at lt
        exact absurd groupLimit (Nat.not_le_of_lt lt)
  · rintro read x rest st st' split ⟨readPrefix, inv, orbitInv, cov, good⟩ stepped
    obtain ⟨groups, count, orbitCount⟩ := st
    rcases collectBody_ok stepped with ⟨full, ⟨⟩⟩ | ⟨_, _, stop⟩ | ⟨_, _, _, _, stop⟩ |
      ⟨_, _, _, _, _, _, stop⟩
    · refine ⟨⟨read, readPrefix, inv⟩, orbitInv, ?_⟩
      rcases List.prefix_or_prefix_of_prefix readPrefix (List.prefix_append pre suf) with
        within | past
      · -- The budget stops the loop inside the prefix: every pair held is of the prefix.
        have kept : (admittedPairs groups.toList).filter
            (· ∈ demandPairs config checks state pre) = admittedPairs groups.toList :=
          List.filter_eq_self.mpr fun p mem => by
            simpa using demandPairs_subset_of_prefix within (inv.admitted_subset mem)
        unfold CoverGood
        rw [kept, inv.counted, full]
        exact Nat.min_le_left _ _
      · exact good past
    · cases stop
    · cases stop
    · cases stop
  · rintro ⟨groups, count, orbitCount⟩ ⟨readPrefix, inv, orbitInv, -, good⟩
    exact ⟨⟨_, readPrefix, inv⟩, orbitInv, good (List.prefix_append pre suf)⟩

/-- The block covers, of a prefix's eligible singles, a sublist that meets the orbit cap's bound.

The sublist's demand is at least `min(budget, |core demand| + min(orbit cap, |orbit demand|))`.

The budget is the signature cap less the slashings' signatures. -/
theorem computeBlockAttestations_covers_demand {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {pre suf : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {out : Array (Attestation preset .pq)}
    (computed :
      computeBlockAttestations config checks state (pre ++ suf) attesterSlashings = .ok out)
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (groupLimit : ((demandPairs config checks state pre).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_PQ.toNat)
    (sameData : SameDataAtRoot config checks state (pre ++ suf)) :
    ∃ groups sub, CollectedGroups config checks state (pre ++ suf) attesterSlashings groups out ∧
      sub.Sublist pre ∧
      min (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
            slashingSignatureCount attesterSlashings)
          ((coreDemand config checks state pre).length +
            min preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
              (orbitDemand config checks state pre).length) ≤
        (demandPairs config checks state sub).length ∧
      ∀ v ∈ sub, ∀ r, collectCheck config checks state v = .ok (some r) →
        ∃ g ∈ groups, g.1 = v.data ∧ ∃ m ∈ g.2, m.attesterIndex = v.attesterIndex := by
  classical
  have fits := slashingSignatureCount_le_of_computeBlockAttestations computed
  rw [computeBlockAttestations_eq, ite_eq_left fits, bind_ok_iff] at computed
  obtain ⟨st, looped, emitted⟩ := computed
  obtain ⟨⟨read, readPrefix, inv⟩, orbitInv, good⟩ :=
    collect_loop_demand looped groupLimit sameData
  have emits := forall₂_of_array_mapM emitted
  set held := admittedPairs st.1.toList with heldEq
  -- The sublist: the eligible singles of the prefix whose pair the groups hold.
  let sub := pre.filter fun v => match collectCheck config checks state v with
    | .ok (some r) => decide ((r, v.attesterIndex) ∈ held)
    | _ => false
  have subHeld : ∀ v ∈ sub, ∀ r, collectCheck config checks state v = .ok (some r) →
      (r, v.attesterIndex) ∈ held := by
    intro v vIn r ok
    have pass := (List.mem_filter.mp vIn).2
    rw [ok] at pass
    simpa using pass
  refine ⟨st.1.toList.map fun g => (g.2.1, g.2.2), sub, ?_, List.filter_sublist, ?_, ?_⟩
  · refine ⟨by simpa using inv.sized, ?_, ?_, ?_⟩
    · -- The pairs held are within the budget, so with the slashings they are within the cap.
      have capped := inv.capped
      rw [← inv.counted] at capped
      have total : (admittedPairs st.1.toList).length +
          slashingSignatureCount attesterSlashings ≤
            preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
        omega
      simpa [admittedPairs, List.length_flatMap, Function.comp_def] using total
    · rw [List.forall₂_map_left_iff]
      exact forall₂_imp_mem emits fun g gIn a emitted =>
        collectedGroup_of_inv within nodup inRange room sameData readPrefix.subset inv gIn emitted
    · have counted := orbitInv.1
      rw [groupMembers, List.filter_flatMap, List.length_flatMap] at counted
      simpa [List.map_map, Function.comp_def, counted] using orbitInv.2
  · refine good.trans (length_le_of_subset (inv.pairs.filter _) (List.nodup_dedup _) ?_)
    intro p mem
    rw [List.mem_filter, decide_eq_true_eq] at mem
    obtain ⟨v, vIn, ok, same⟩ := mem_demandPairs.mp mem.2
    refine mem_demandPairs.mpr ⟨v, List.mem_filter.mpr ⟨vIn, ?_⟩, ok, same⟩
    rw [ok]
    simpa [same] using mem.1
  · intro v vIn r eligible
    have h := subHeld v vIn r eligible
    simp only [heldEq, admittedPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨g, gIn, m, mIn, sameRoot, sameIndex⟩ := h
    obtain ⟨-, ⟨w, wIn, wData⟩, members⟩ := inv.group g gIn
    refine ⟨(g.2.1, g.2.2), List.mem_map.mpr ⟨g, gIn, rfl⟩, ?_, m, mIn, sameIndex⟩
    rw [← wData]
    exact sameData w (readPrefix.subset (members w wIn).1) v
      (List.mem_append_left _ (List.mem_of_mem_filter vIn)) r
      (sameRoot ▸ (members w wIn).2) eligible

/-- Every successful run of the collector emits its groups in order, within both caps. -/
theorem computeBlockAttestations_groups {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles attesterSlashings = .ok out)
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (sameData : SameDataAtRoot config checks state singles) :
    ∃ groups, CollectedGroups config checks state singles attesterSlashings groups out := by
  have fits := slashingSignatureCount_le_of_computeBlockAttestations computed
  obtain ⟨groups, collected, -⟩ := computeBlockAttestations_covers (pre := []) (suf := singles)
    computed within nodup inRange room (by simpa [demandPairs] using fits) (by simp [demandPairs])
    (by simp) sameData
  exact ⟨groups, collected⟩

/-- A group of a successful collector loop holds eligible singles of the input with its data. -/
theorem collected_group_members {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {signatureBudget : Nat} {singles : List SingleAttestationPq}
    {st : Array CollectorGroup × Nat × Nat}
    (looped : forIn singles ((#[] : Array CollectorGroup), 0, 0)
      (collectBody config checks state signatureBudget) = .ok st)
    (sameData : SameDataAtRoot config checks state singles)
    {key : Root} {data : AttestationData} {members : List SingleAttestationPq}
    (gIn : (key, data, members) ∈ st.1.toList) :
    ∀ m ∈ members, m ∈ singles ∧ m.data = data ∧
      collectCheck config checks state m = .ok (some key) := by
  obtain ⟨⟨read, readPrefix, inv⟩, -⟩ := collect_loop (pre := []) (suf := singles) looped
    (by simp [demandPairs]) (by simp [demandPairs]) (by simp)
  obtain ⟨-, ⟨w, wIn, wData⟩, eligible⟩ := inv.group _ gIn
  intro m mIn
  exact ⟨readPrefix.subset (eligible m mIn).1,
    (sameData m (readPrefix.subset (eligible m mIn).1) w (readPrefix.subset (eligible w wIn).1)
      key (eligible m mIn).2 (eligible w wIn).2).trans wData, (eligible m mIn).2⟩

/-- The collector succeeds when every read of its checks succeeds.

Those reads include the attesting set of each single's slot epoch, which the orbit read takes.

Eligible singles with one data root must have one data.

The signature cap must fit the signatures of an attestation.

The signatures of the attester slashings must be within the signature cap.

The committees of each group that the collector loop forms must fit the bits of an attestation.

The emission checks that (`HonestProposer.lean:370–385`). -/
theorem computeBlockAttestations_ok {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    (reads : ∀ s ∈ singles, ∃ result, collectCheck config checks state s = .ok result)
    (sameData : SameDataAtRoot config checks state singles)
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (slashingsFit : slashingSignatureCount attesterSlashings ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (committeesFit : ∀ st, forIn singles ((#[] : Array CollectorGroup), 0, 0)
        (collectBody config checks state (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
          slashingSignatureCount attesterSlashings)) = .ok st →
      ∀ key data members, (key, data, members) ∈ st.1.toList →
      ∀ committees, List.Forall₂ (fun i c => getBeaconCommittee state data.slot i = .ok c)
        (sortedSet (members.map (·.committeeIndex))) committees →
      (committees.map Array.size).sum ≤ maxAttesters preset .pq) :
    ∃ out, computeBlockAttestations config checks state singles attesterSlashings = .ok out := by
  obtain ⟨st, looped⟩ := forIn_exists_ok ((#[] : Array CollectorGroup), 0, 0)
    fun s mem acc => collectBody_exists_ok (reads s mem)
      (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
        slashingSignatureCount attesterSlashings) acc
  obtain ⟨⟨read, readPrefix, inv⟩, -⟩ := collect_loop (pre := []) (suf := singles) looped
    (by simp [demandPairs]) (by simp [demandPairs]) (by simp)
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
    -- The bits are the seats of the group's committees, which fit.
    obtain ⟨committees, committeesRead, bitsEq⟩ := committees_loop loopOk
    have bitsFit : bits.size ≤ maxAttesters preset .pq := by
      have sum := committeesFit st looped key data members gIn' committees committeesRead
      rw [bitsEq]
      simpa [groupSeats, List.length_flatMap] using sum
    -- The members number at most the pairs held, so at most the budget and the signature cap.
    have few : members.length ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
      refine Nat.le_trans (length_le_admittedPairs gIn') ?_
      rw [inv.counted]
      exact inv.capped.trans (Nat.sub_le _ _)
    have fits : ((members.mergeSort fun a b => decide (a.attesterIndex ≤ b.attesterIndex)).map
        (·.signature)).toArray.size ≤
        preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat := by
      rw [List.size_toArray, List.length_map, List.length_mergeSort]
      exact few.trans budget
    simp only [bind, Except.bind, bitsFit, fits, ↓reduceDIte]
    exact ⟨_, rfl⟩
  exact ⟨out, by rw [computeBlockAttestations_eq, ite_eq_left slashingsFit, looped]; exact emitted⟩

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

/-- The emitted groups give the premise of `signatureCount_of_pqGroups`.

The body must have the output as its attestations. -/
theorem CollectedGroups.counts {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {groups : List (AttestationData × List SingleAttestationPq)}
    {out : Array (Attestation preset .pq)}
    (collected : CollectedGroups config checks state singles attesterSlashings groups out) :
    List.Forall₂ (fun a members => a.aggregationBits.bits.count true =
      (members.map SingleAttestationPq.attesterIndex).toFinset.card)
      out.toList (groups.map (·.2)) := by
  rw [List.forall₂_map_right_iff]
  exact forall₂_imp_mem collected.2.2.1.flip fun _ _ _ group => CollectedGroup.count_bits group

/-! ## The preset bounds -/

/-- The registry within its limit leaves room for the committees of every epoch.

The limit must leave that room. -/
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

/-! ## The attestation step of an emitted group -/

/-- The indices of the set bits from a start increase strictly, and are at least the start. -/
private theorem filterMap_zipIdx_increasing (bits : List Bool) (start : Nat)
    (small : start + bits.length ≤ 2 ^ 64) :
    ((bits.zipIdx start).filterMap fun (bit, index) =>
        if bit then some index.toUInt64 else none).Pairwise (· < ·) ∧
      ∀ index ∈ (bits.zipIdx start).filterMap (fun (bit, index) =>
        if bit then some index.toUInt64 else none), start ≤ index.toNat := by
  induction bits generalizing start with
  | nil => simp
  | cons bit rest ih =>
    obtain ⟨increasing, above⟩ := ih (start + 1) (by simp at small; omega)
    have startNat : start.toUInt64.toNat = start := by
      have lt : start < 2 ^ 64 := by simp at small; omega
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]
    rw [List.zipIdx_cons, List.filterMap_cons]
    cases bit with
    | false =>
      refine ⟨increasing, fun index member => ?_⟩
      have := above index member
      omega
    | true =>
      refine ⟨List.pairwise_cons.mpr ⟨fun index member => ?_, increasing⟩, fun index member => ?_⟩
      · rw [UInt64.lt_iff_toNat_lt, startNat]
        have := above index member
        omega
      · rcases List.mem_cons.mp member with rfl | member
        · rw [startNat]
        · have := above index member
          omega

/-- Committee bits that mark the members of a strictly increasing list name that list.

The members must be below the size of the bits. -/
theorem getCommitteeIndices_ofFn_contains {count : UInt64} {indices : List CommitteeIndex}
    (increasing : indices.Pairwise (· < ·)) (inside : ∀ index ∈ indices, index < count) :
    getCommitteeIndices (⟨Vector.ofFn fun i : Fin count.toNat =>
      indices.contains i.val.toUInt64⟩ : Bitvector count.toNat) = indices := by
  have small := count.toNat_lt
  unfold getCommitteeIndices
  refine List.Pairwise.eq_of_mem_iff
    (filterMap_zipIdx_increasing _ 0 (by simpa using small.le)).1 increasing fun index => ?_
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    List.mem_zipIdx_iff_getElem?, Prod.exists, Vector.toList_ofFn, List.getElem?_ofFn]
  constructor
  · rintro ⟨bit, position, found, set, rfl⟩
    subst set
    split at found
    · simpa [List.contains_iff_mem] using found.symm
    · cases found
  · intro member
    have below := UInt64.lt_iff_toNat_lt.mp (inside index member)
    refine ⟨true, index.toNat, ?_, rfl, by simp⟩
    simp [below, member]

/-- Bits that hold one bit per member of a committee give its members whose bit is set. -/
theorem committeeAttesters_of_split {f : ValidatorIndex → Bool}
    {committee : Array ValidatorIndex} {bits : Array Bool} {before after : List Bool}
    (split : bits.toList = before ++ (committee.toList.map f ++ after)) :
    ∃ attesters, committeeAttesters bits before.length committee = .ok attesters ∧
      ∀ index, index ∈ attesters ↔ index ∈ committee ∧ f index = true := by
  have sized : before.length + committee.size ≤ bits.size := by
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.length_append, List.length_map] at lengths
    omega
  have read : ∀ seat (inside : seat < committee.size),
      bits.getD (before.length + seat) false = f committee[seat] := by
    intro seat inside
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, split,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using inside)]
    simp [inside]
  obtain ⟨attesters, computed⟩ :
      ∃ attesters, committeeAttesters bits before.length committee = .ok attesters := by
    unfold committeeAttesters
    rw [dite_eq_right (by omega)]
    exact ⟨_, rfl⟩
  refine ⟨attesters, computed, fun index => ?_⟩
  rw [mem_committeeAttesters_iff computed]
  constructor
  · rintro ⟨seat, inside, rfl, set⟩
    rw [read seat inside] at set
    exact ⟨Array.getElem_mem inside, set⟩
  · rintro ⟨member, set⟩
    obtain ⟨seat, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    exact ⟨seat, inside, rfl, by rw [read seat inside]; exact set⟩

/-- A shuffle of an epoch that has a value read the checked active list and its length.

So the checked count of committees per slot is the pure count. -/
private theorem getCommitteeCountPerSlotChecked_of_shuffle {fork : Fork}
    {state : BeaconState preset fork} {epoch : Epoch} {active : Array ValidatorIndex}
    {shuffled : Array UInt64} (shuffleOk : attesterShuffle state epoch = .ok (active, shuffled)) :
    getCommitteeCountPerSlotChecked state epoch = .ok (getCommitteeCountPerSlot state epoch) := by
  simp only [attesterShuffle, bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure]
    at shuffleOk
  obtain ⟨_, _, list, checked, count, countOk, _⟩ := shuffleOk
  have read :
      getCommitteeCountPerSlotChecked state epoch = .ok (committeeCountOf preset count) := by
    simp only [getCommitteeCountPerSlotChecked, checked, liftArith, bind, Except.bind]
    simp only [List.size_toArray] at countOk
    simp [Except.mapError, countOk, pure, Except.pure]
  rw [read, ← getCommitteeCountPerSlotChecked_ok read]

/-- From Electra, committees of a slot with bits for their members pass the size check.

Each committee must have a marked member. -/
theorem attestationCommitteesSize_of_split {fork : Fork} {state : BeaconState preset fork}
    {data : AttestationData}
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    {f : ValidatorIndex → Bool} {bits : Array Bool} {indices : List CommitteeIndex}
    {committees : List (Array ValidatorIndex)}
    (reads : List.Forall₂ (fun i c => getBeaconCommittee state data.slot i = .ok c ∧
      i < getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot) ∧
      ∃ v ∈ c, f v = true) indices committees)
    {before : List Bool}
    (split : bits.toList = before ++ committees.flatMap fun c => c.toList.map f) :
    attestationCommitteesSize state data bits indices before.length = .ok bits.size := by
  induction reads generalizing before with
  | nil =>
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.flatMap_nil, List.append_nil] at lengths
    rw [attestationCommitteesSize_nil, lengths]
  | @cons i c is cs head _ ih =>
    obtain ⟨committeeOk, below, v, vIn, marked⟩ := head
    rw [List.flatMap_cons, ← List.append_assoc] at split
    obtain ⟨attesters, attestersOk, members⟩ :=
      committeeAttesters_of_split (List.append_assoc _ _ _ ▸ split)
    have someAttester : attesters ≠ [] :=
      List.ne_nil_of_mem ((members v).mpr ⟨vIn, marked⟩)
    have rest : attestationCommitteesSize state data bits is (before.length + c.size) =
        .ok bits.size := by simpa using ih split
    -- The committee read the shuffle of its epoch, which read the checked count.
    obtain ⟨active, shuffled, shuffleOk⟩ :=
      attesterShuffle_ok_of_getBeaconCommittee committeeOk (Array.size_pos_of_mem vIn)
    rw [attestationCommitteesSize_cons, slotEpoch,
      getCommitteeCountPerSlotChecked_of_shuffle shuffleOk, committeeOk]
    simp only [liftAccessor, mapError_ok_bind, ensure, below, ↓reduceIte, ok_bind, attestersOk,
      ne_eq, someAttester, not_false_eq_true, rest]

/-- From Electra, bits for the members of committees of a slot show the marked members. -/
theorem committeesAttestersOf_of_split {fork : Fork} {state : BeaconState preset fork}
    {slot : Slot} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset slot) = .ok (active, shuffled))
    {f : ValidatorIndex → Bool} {bits : Array Bool} {indices : List CommitteeIndex}
    {committees : List (Array ValidatorIndex)}
    (reads : List.Forall₂ (fun i c => getBeaconCommittee state slot i = .ok c) indices committees)
    {before : List Bool}
    (split : bits.toList = before ++ committees.flatMap fun c => c.toList.map f) :
    ∃ attesters, committeesAttestersOf preset slot bits
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)) active shuffled
        indices before.length = .ok attesters ∧
      ∀ index, index ∈ attesters ↔ (∃ c ∈ committees, index ∈ c) ∧ f index = true := by
  induction reads generalizing before with
  | nil => exact ⟨[], rfl, by simp⟩
  | @cons i c is cs head _ ih =>
    rw [List.flatMap_cons, ← List.append_assoc] at split
    obtain ⟨here, hereOk, members⟩ :=
      committeeAttesters_of_split (List.append_assoc _ _ _ ▸ split)
    obtain ⟨there, thereOk, others⟩ := ih split
    simp only [List.length_append, List.length_map, Array.length_toList] at thereOk
    refine ⟨here ++ there, ?_, fun index => ?_⟩
    · rw [committeesAttestersOf_cons_of_attesterShuffle shuffleOk, head]
      simp only [bind, Except.bind, hereOk, thereOk, pure, Except.pure]
    · rw [List.mem_append, members, others]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- Members with distinct attesters, sorted by attester, have strictly increasing attesters. -/
theorem sortedAttesters_increasing {members : List SingleAttestationPq}
    (distinct : (members.map (·.attesterIndex)).Nodup) :
    ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).map
      (·.attesterIndex)).Pairwise (· < ·) := by
  have sorted := List.pairwise_mergeSort (le := fun a b : SingleAttestationPq =>
      decide (a.attesterIndex ≤ b.attesterIndex))
    (fun a b c ab bc => by simp only [decide_eq_true_eq] at *; exact UInt64.le_trans ab bc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact (UInt64.le_total _ _))
    members
  have nodup : ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).map
      (·.attesterIndex)).Nodup :=
    ((List.mergeSort_perm _ _).map _).nodup_iff.mpr distinct
  rw [List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at nodup
  exact (sorted.and nodup).imp fun ⟨le, ne⟩ =>
    UInt64.lt_of_le_of_ne (by simpa using le) ne

/-- Strictly increasing indices are their own sorted set. -/
private theorem sortedSet_eq_self' {indices : List ValidatorIndex}
    (sorted : indices.Pairwise (· < ·)) : sortedSet indices = indices :=
  (sorted.eq_of_mem_iff (sortedSet_sorted _) fun _ => mem_sortedSet.symm).symm

/-- From PQ, an emitted group passes the reads of its attestation step on its collection state.

They are its committees, its signers in order of index, and its signatures.

The slot has at least one committee position, and the target is the epoch of the slot. -/
private theorem CollectedGroup.reads_of_positions {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {data : AttestationData} {members : List SingleAttestationPq}
    {a : Attestation preset .pq}
    -- The collector emits `a` for the group of `members` with the data `data`.
    (group : CollectedGroup config checks state singles data members a)
    -- A slot has a committee position.
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- The target is the epoch of the slot.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    -- The data index is 0 or 1.
    (payload : data.index < 2) :
    -- The attestation passes the committee check.
    checkAttestationCommittees state a = .ok () ∧
      -- Its signers are the attesters of the members, in order of index.
      getAttestingIndices state a =
        .ok ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).map
          (·.attesterIndex)) ∧
      -- Its indexed form is valid.
      ∃ indexed, getIndexedAttestation state a = .ok indexed ∧
        isValidIndexedAttestation config checks state indexed = .ok true := by
  obtain ⟨sameData, nonempty, distinct, eligible, committees, reads, -, covered, bits,
    committeeBits, signatures⟩ := group
  set f := fun v => members.any fun m => m.attesterIndex == v with fEq
  set L := sortedSet (members.map (·.committeeIndex)) with LEq
  set sorted := members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex with sortedEq
  -- Each member is eligible at the data of the group.
  have facts : ∀ m ∈ members, m.data = data ∧ ∃ r, collectCheck config checks state m =
      .ok (some r) := fun m mIn => ⟨(eligible m mIn).2.1, (eligible m mIn).2.2⟩
  -- Each index of the group is that of a member, which its committee holds and marks.
  have indexOf : ∀ i ∈ L, ∃ m ∈ members, m.committeeIndex = i := by
    intro i mem
    obtain ⟨m, mIn, rfl⟩ := List.mem_map.mp (mem_sortedSet.mp mem)
    exact ⟨m, mIn, rfl⟩
  have memberRead : ∀ m ∈ members,
      m.committeeIndex < getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot) ∧
      ∃ c, getBeaconCommittee state data.slot m.committeeIndex = .ok c ∧ m.attesterIndex ∈ c := by
    intro m mIn
    obtain ⟨same, r, ok⟩ := facts m mIn
    obtain ⟨below, ⟨c, cOk, cIn⟩, -⟩ := collectCheck_some ok
    rw [same] at below cOk
    exact ⟨below, c, cOk, cIn⟩
  have reads' : List.Forall₂ (fun i c => getBeaconCommittee state data.slot i = .ok c ∧
      i < getCommitteeCountPerSlot state (computeEpochAtSlot preset data.slot) ∧
      ∃ v ∈ c, f v = true) L committees := by
    refine forall₂_imp_mem reads fun i iIn c read => ⟨read, ?_⟩
    obtain ⟨m, mIn, rfl⟩ := indexOf i iIn
    obtain ⟨below, c', cOk, cIn⟩ := memberRead m mIn
    rw [read, Except.ok.injEq] at cOk
    subst cOk
    exact ⟨below, m.attesterIndex, cIn, List.any_eq_true.mpr ⟨m, mIn, by simp⟩⟩
  -- The committee bits name the indices of the group.
  have named : getCommitteeIndices (a.committeeBits (by decide)) = L := by
    have shape : a.committeeBits (by decide) = ⟨Vector.ofFn fun i =>
        L.contains i.val.toUInt64⟩ := by
      cases h : a.committeeBits (by decide)
      rw [h] at committeeBits
      simp only at committeeBits
      rw [committeeBits]
    rw [shape]
    refine getCommitteeIndices_ofFn_contains (sortedSet_sorted _) fun i iIn => ?_
    obtain ⟨m, mIn, rfl⟩ := indexOf i iIn
    have atLeastOne : max (1 : UInt64) preset.MAX_COMMITTEES_PER_SLOT =
        preset.MAX_COMMITTEES_PER_SLOT := by
      simp only [max]
      split
      · rfl
      · rename_i h
        exact absurd (UInt64.le_iff_toNat_le.mpr (show (1 : UInt64).toNat ≤ _ from positions)) h
    have le := getCommitteeCountPerSlot_le state (computeEpochAtSlot preset data.slot)
    rw [atLeastOne] at le
    exact UInt64.lt_of_lt_of_le (memberRead m mIn).1 le
  have split : a.aggregationBits.bits.toList =
      [] ++ committees.flatMap fun c => c.toList.map f := by
    rw [bits]
    simp [groupSeats, List.map_flatMap]
  have Lnonempty : L ≠ [] := by
    obtain ⟨m, mIn⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.ne_nil_of_mem (mem_sortedSet.mpr (List.mem_map_of_mem mIn))
  -- The committee check.
  have committeesOk : checkAttestationCommittees state a = .ok () := by
    have size := attestationCommitteesSize_of_split (sameData ▸ slotEpoch) (f := f)
      (bits := a.aggregationBits.bits) (sameData ▸ named ▸ reads') split
    unfold checkAttestationCommittees
    simp only [show Fork.pectra ≤ Fork.pq by decide, show Fork.glamsterdam ≤ Fork.pq by decide,
      ↓reduceDIte, ↓reduceIte, ensure, sameData, payload, named]
    simp only [List.length_nil] at size
    rw [named, sameData] at *
    simp [size, bind, Except.bind]
  -- The signers, cut from the shuffle of the epoch of the slot.
  obtain ⟨i0, iIn0⟩ := List.exists_mem_of_ne_nil _ Lnonempty
  obtain ⟨c0, -, read0, -, v0, vIn0, -⟩ := exists_of_mem_forall₂ reads'.flip iIn0
  obtain ⟨active, shuffled, shuffleOk⟩ :=
    attesterShuffle_ok_of_getBeaconCommittee read0 (Array.size_pos_of_mem vIn0)
  obtain ⟨attesters, attestersOk, attesterMembers⟩ :=
    committeesAttestersOf_of_split shuffleOk (f := f) (bits := a.aggregationBits.bits) reads split
  simp only [List.length_nil] at attestersOk
  have attestersEq : sortedSet attesters = sorted.map (·.attesterIndex) := by
    refine (sortedSet_sorted _).eq_of_mem_iff (sortedAttesters_increasing distinct) fun v => ?_
    rw [mem_sortedSet, attesterMembers, List.mem_map]
    constructor
    · rintro ⟨-, marked⟩
      obtain ⟨m, mIn, same⟩ := List.any_eq_true.mp marked
      exact ⟨m, List.mem_mergeSort.mpr mIn, by simpa using same⟩
    · rintro ⟨m, mIn, rfl⟩
      have mIn' := List.mem_mergeSort.mp mIn
      obtain ⟨c, cIn, vIn⟩ := List.mem_flatMap.mp (covered m mIn')
      exact ⟨⟨c, cIn, Array.mem_toList_iff.mp vIn⟩,
        List.any_eq_true.mpr ⟨m, mIn', by simp⟩⟩
  have indicesOk : getAttestingIndices state a = .ok (sorted.map (·.attesterIndex)) := by
    rw [getAttestingIndices_of_attesterShuffle (sameData ▸ shuffleOk)]
    unfold attestingIndicesOf
    rw [dite_eq_left (show Fork.pectra ≤ Fork.pq by decide), named, sameData]
    simp only [attestersOk, bind, Except.bind, pure, Except.pure, attestersEq]
  refine ⟨committeesOk, indicesOk, ?_⟩
  -- The indexed attestation keeps the signers, the data and the signatures.
  --
  -- The signers are at most the bits, which the type bounds.
  have fitsPq : (sorted.map (·.attesterIndex)).length ≤ maxAttesters preset .pq :=
    Nat.le_trans (length_getAttestingIndices_le indicesOk) a.aggregationBits.size_le_limit
  refine ⟨_, by
    simp only [getIndexedAttestation, indicesOk, bind, Except.bind, indexedAttestationOf]
    rw [dite_eq_left fitsPq]
    rfl, ?_⟩
  -- A member gives the domain and the signing root of the data.
  obtain ⟨m0, m0In⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨same0, r0, ok0⟩ := facts m0 m0In
  obtain ⟨-, -, ⟨domain, root, domainOk, rootOk, -⟩, -⟩ := collectCheck_some ok0
  rw [same0] at domainOk rootOk
  have sortedLength : sorted.length = members.length := by simp [sortedEq]
  have increasing := sortedAttesters_increasing distinct
  unfold isValidIndexedAttestation
  simp only [ForkList.data_ofSszList, List.toList_toArray]
  -- The type of the indices bounds their count, so only the first two shapes are checked.
  have shape : ¬(sorted.map (·.attesterIndex) = [] ∨
      sorted.map (·.attesterIndex) ≠ sortedSet (sorted.map (·.attesterIndex))) := by
    rintro (empty | unsorted)
    · have lengths := congrArg List.length empty
      rw [List.length_map, sortedLength, List.length_nil, List.length_eq_zero_iff] at lengths
      exact nonempty lengths
    · exact unsorted (sortedSet_eq_self' increasing).symm
  have size : (a.signature.xmss (Nat.le_refl _)).data.size =
      (sorted.map (·.attesterIndex)).length := by
    rw [signatures, List.size_toArray, List.length_map, List.length_map]
  refine (ite_eq_right shape).trans ?_
  refine (dite_eq_left (show Fork.pq ≤ Fork.pq by decide)).trans ((dite_eq_left size).trans ?_)
  simp only [sameData, domainOk, rootOk, liftAccessor, liftSsz, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  refine allM_ok_true_of_forall fun i _ => ?_
  have iLt : i.val < sorted.length := by simpa using i.isLt
  have mIn : sorted[i.val] ∈ members := List.mem_mergeSort.mp (List.getElem_mem iLt)
  obtain ⟨same, r, ok⟩ := facts _ mIn
  obtain ⟨-, -, ⟨domain', root', domainOk', rootOk', verified⟩, -⟩ := collectCheck_some ok
  -- The registry holds the record of each signer, whose key is the one the checks read.
  obtain ⟨attester, found⟩ := collectCheck_found ok
  rw [getValidatorXmssPubkey_of_getValidator found] at verified
  have found' : getValidator state (sorted.map (·.attesterIndex))[i.val] = .ok attester := by
    simpa using found
  rw [Fin.getElem_fin, found']
  simp only
  rw [same, domainOk, Except.ok.injEq] at domainOk'
  subst domainOk'
  rw [same, rootOk, Except.ok.injEq] at rootOk'
  subst rootOk'
  have slice : ∀ (proof : Fork.pq ≤ Fork.pq) (bound : (a.signature.xmss proof).data.size =
      (sorted.map (·.attesterIndex)).length),
      (a.signature.xmss proof).data[i.val]'(Nat.lt_of_lt_of_eq i.isLt bound.symm) =
        sorted[i.val].signature := by
    intro proof bound
    simp only [signatures, List.getElem_toArray, List.getElem_map]
  rw [slice _ size, verified]

/-- From PQ, an emitted group passes the reads of its attestation step on its collection state.

They are its committees, its signers in order of index, and its signatures.

The registry stays within its limit, and the slot has at least one committee position.

The signature cap fits an attestation, and the target is the epoch of the slot. -/
theorem CollectedGroup.reads {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {data : AttestationData} {members : List SingleAttestationPq}
    {a : Attestation preset .pq}
    -- The collector emits `a` for the group of `members` with the data `data`.
    (group : CollectedGroup config checks state singles data members a)
    -- The registry stays within its limit.
    (_within : state.RegistryWithinLimit)
    -- A slot has a committee position.
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- The signature cap of a block fits one attestation.
    (_budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- The group has at most that many members.
    (_few : members.length ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    -- The target is the epoch of the slot.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    -- The data index is 0 or 1.
    (payload : data.index < 2) :
    -- The attestation passes the committee check.
    checkAttestationCommittees state a = .ok () ∧
      -- Its signers are the attesters of the members, in order of index.
      getAttestingIndices state a =
        .ok ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).map
          (·.attesterIndex)) ∧
      -- Its indexed form is valid.
      ∃ indexed, getIndexedAttestation state a = .ok indexed ∧
        isValidIndexedAttestation config checks state indexed = .ok true :=
  group.reads_of_positions positions slotEpoch payload

/-- **Each vote that the collector groups is in an attestation of the block.**

That attestation passes the reads of its attestation step on the collection state. -/
theorem CollectedGroups.exists_attestation {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {slashings : List (AttesterSlashing preset .pq)}
    {groups : List (AttestationData × List SingleAttestationPq)}
    {out : Array (Attestation preset .pq)}
    -- The collector emits `out`, with these groups.
    (collected : CollectedGroups config checks state singles slashings groups out)
    {data : AttestationData} {v : ValidatorIndex}
    -- A group holds a single with this data and attester.
    (held : ∃ g ∈ groups, g.1 = data ∧ ∃ m ∈ g.2, m.attesterIndex = v) :
    -- An attestation of the block has that data.
    ∃ a ∈ out, a.data = data ∧
      -- It passes the committee check.
      checkAttestationCommittees state a = .ok () ∧
      -- Its indexed form is valid.
      (∃ indexed, getIndexedAttestation state a = .ok indexed ∧
        isValidIndexedAttestation config checks state indexed = .ok true) ∧
      -- The state reads the attester among its signers.
      ∃ signers, getAttestingIndices state a = .ok signers ∧ v ∈ signers := by
  obtain ⟨g, gIn, rfl, m, mIn, rfl⟩ := held
  obtain ⟨a, aIn, group⟩ := exists_mem_of_forall₂ collected.2.2.1 gIn
  obtain ⟨-, same, r, eligible⟩ := group.2.2.2.1 m mIn
  have facts := collectCheck_includable eligible
  rw [same] at facts
  -- The signatures of a nonempty group fit their list, so a slot has a committee position.
  have positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat := by
    obtain ⟨-, -, -, -, _, -, -, -, -, -, signatures⟩ := group
    have bound := (a.signature.xmss (Nat.le_refl _)).bound
    rw [signatures] at bound
    simp only [List.size_toArray, List.length_map, List.length_mergeSort] at bound
    have some := List.length_pos_of_mem mIn
    refine Nat.pos_of_ne_zero fun zero => ?_
    simp [zero] at bound
    simp [bound] at some
  obtain ⟨committees, signers, valid⟩ :=
    group.reads_of_positions positions facts.slotEpoch facts.indexed.1
  exact ⟨a, Array.mem_toList_iff.mp aIn, group.1, committees, valid, _, signers,
    List.mem_map.mpr ⟨m, List.mem_mergeSort.mpr mIn, rfl⟩⟩

/-! ## Signed duties and the transport of reads -/

/-- From PQ: an attester duty that its validator signed with its registered XMSS key.

The single names a committee position below the count of its slot.

The committee at that position holds the attester.

The registry holds a registration of the attester, and the first match is used.

Its key verifies the signature at the attester signing root of the data.

That root has the domain of the target epoch of the data.

The data has a root. -/
structure PqSignedDuty (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (s : SingleAttestationPq) : Prop where
  /-- The committee position is below the count of the slot. -/
  inRange : s.committeeIndex < getCommitteeCountPerSlot state
    (computeEpochAtSlot preset s.data.slot)
  /-- The checked count of the slot succeeds, at that count. -/
  counted : getCommitteeCountPerSlotChecked state (computeEpochAtSlot preset s.data.slot) =
    .ok (getCommitteeCountPerSlot state (computeEpochAtSlot preset s.data.slot))
  /-- The committee at that position holds the attester. -/
  seated : ∃ committee, getBeaconCommittee state s.data.slot s.committeeIndex = .ok committee ∧
    s.attesterIndex ∈ committee
  /-- The XMSS key of the attester's record signs the attester root of the data. -/
  signed : ∃ domain root,
    getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) = .ok domain ∧
    computeSigningRoot s.data domain = .ok root ∧
    checks.xmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex)
      (pqSigningMessage root) s.signature = true
  /-- The data has a root. -/
  rooted : ∃ r, SszType.hashTreeRoot s.data = .ok r

/-- Let the attesting sets be in range.

Then the collector accepts a signed duty whose data passes the block checks.

It returns the duty's data root. -/
theorem collectCheck_of_pqSignedDuty {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {s : SingleAttestationPq}
    (inRange : AttestingSetsInRange state)
    (includable : singleDataIncludable state s.data = .ok true)
    (duty : PqSignedDuty config checks state s) :
    ∃ r, SszType.hashTreeRoot s.data = .ok r ∧
      collectCheck config checks state s = .ok (some r) := by
  obtain ⟨below, counted, ⟨committee, committeeOk, seat⟩, ⟨domain, root,
    domainOk, rootOk, verified⟩, r, rootedOk⟩ := duty
  refine ⟨r, rootedOk, ?_⟩
  -- The collector reads the count at the target epoch, which is the epoch of the slot.
  rw [← (singleDataIncludable_eq_true includable).slotEpoch] at below counted
  have notAbove : ¬s.committeeIndex ≥ getCommitteeCountPerSlot state s.data.target.epoch :=
    UInt64.not_le.mpr below
  have contains : (!committee.contains s.attesterIndex) = false := by simpa using seat
  -- A member of a committee is active, so the registry holds its record.
  obtain ⟨attester, found⟩ : ∃ attester, getValidator state s.attesterIndex = .ok attester :=
    ⟨_, getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem
      (lt_size_of_mem_getActiveValidatorIndices inRange
        (mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk seat)))⟩
  have passes : (!checks.xmssVerify attester.xmssPubkey (pqSigningMessage root)
      s.signature) = false := by
    rw [← getValidatorXmssPubkey_of_getValidator (heze := by decide) found, verified]
    rfl
  unfold collectCheck
  simp only [includable, Bool.not_true, counted, notAbove, ↓reduceIte, committeeOk,
    Except.mapError, bind, Except.bind, contains, Bool.false_eq_true, domainOk, found, rootOk,
    passes, rootedOk, pure, Except.pure]

/-! ## The validator keys through the operations before attestations -/

/-- Two PQ states whose validators hold the same key fields, so the same XMSS keys. -/
def XmssKeysKept (s t : BeaconState preset .pq) : Prop :=
  validatorKeyFields t = validatorKeyFields s

theorem XmssKeysKept.refl (s : BeaconState preset .pq) : XmssKeysKept s s := rfl

theorem XmssKeysKept.trans {s u t : BeaconState preset .pq}
    (one : XmssKeysKept s u) (two : XmssKeysKept u t) : XmssKeysKept s t :=
  Eq.trans two one

/-- States whose validators hold the same key fields read the same XMSS key at every index. -/
theorem XmssKeysKept.getValidatorXmssPubkey_eq {s t : BeaconState preset .pq}
    (kept : XmssKeysKept s t) (index : ValidatorIndex) :
    getValidatorXmssPubkey t (by decide) index = getValidatorXmssPubkey s (by decide) index := by
  have sizes : t.validators.data.size = s.validators.data.size := by
    simpa [validatorKeyFields] using congrArg List.length kept
  by_cases inside : index.toNat < s.validators.data.size
  · exact getValidatorXmssPubkey_eq_of_keyFields_prefix (kept ▸ List.prefix_refl _) _ inside
  · have outside : ¬ index.toNat < t.validators.data.size := sizes ▸ inside
    unfold getValidatorXmssPubkey
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt inside),
      Array.getElem?_eq_none (Nat.le_of_not_lt outside)]

/-- The reads of the collector at one epoch of attestation data, kept from one state to another.

The committees of the slots of the epoch and the count of committees of a slot are the same.

So are the attester domain of the epoch and the key fields of the validators.

So is the result of the data checks of each single attestation. -/
structure AttesterReadsKept (config : Config) (epoch : Epoch) (s t : BeaconState preset .pq) :
    Prop where
  /-- The committees of the slots of the epoch. -/
  committees : ∀ slot index, computeEpochAtSlot preset slot = epoch →
    getBeaconCommittee t slot index = getBeaconCommittee s slot index
  /-- The checked count of committees of a slot of the epoch. -/
  count : getCommitteeCountPerSlotChecked t epoch = getCommitteeCountPerSlotChecked s epoch
  /-- The attester domain at each target epoch. -/
  domain : ∀ target, getDomain config t DOMAIN_BEACON_ATTESTER (some target) =
    getDomain config s DOMAIN_BEACON_ATTESTER (some target)
  /-- The key fields of the validators, so their XMSS keys. -/
  keys : XmssKeysKept s t
  /-- The data checks of the single attestations, with the same result or error. -/
  includable : ∀ data, singleDataIncludable t data = singleDataIncludable s data

/-- The checks of the collector on a single at the kept epoch read the same in both states. -/
theorem AttesterReadsKept.collectCheck_eq {config : Config} {checks : SignatureChecks}
    {epoch : Epoch} {s t : BeaconState preset .pq} (kept : AttesterReadsKept config epoch s t)
    {x : SingleAttestationPq} (atEpoch : computeEpochAtSlot preset x.data.slot = epoch) :
    collectCheck config checks t x = collectCheck config checks s x := by
  have key := kept.keys.getValidatorXmssPubkey_eq x.attesterIndex
  have count := kept.count
  rw [← atEpoch] at count
  -- The data checks read the same, and when they pass the target epoch is the epoch of the slot.
  unfold collectCheck
  rw [kept.includable x.data]
  cases includableOk : singleDataIncludable s x.data with
  | error e => simp [bind, Except.bind]
  | ok includable =>
  cases includable
  · simp [bind, Except.bind, pure, Except.pure]
  simp only [bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [← (singleDataIncludable_eq_true includableOk).slotEpoch] at count
  have sizes : t.validators.data.size = s.validators.data.size := by
    simpa [validatorKeyFields] using congrArg List.length kept.keys
  -- Both registries hold the attester's record or neither does, and its key is the same.
  by_cases inside : x.attesterIndex.toNat < s.validators.data.size
  · have foundS : getValidator s x.attesterIndex = .ok s.validators.data[x.attesterIndex.toNat] :=
      getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)
    have foundT : getValidator t x.attesterIndex =
        .ok t.validators.data[x.attesterIndex.toNat] :=
      getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem (sizes ▸ inside))
    rw [getValidatorXmssPubkey_of_getValidator foundS,
      getValidatorXmssPubkey_of_getValidator foundT] at key
    simp only [count, kept.committees _ _ atEpoch, kept.domain, foundS, foundT,
      Except.mapError, key]
  · have same : getValidator t x.attesterIndex = getValidator s x.attesterIndex := by
      unfold getValidator
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt inside),
        Array.getElem?_eq_none (Nat.le_of_not_lt (sizes ▸ inside))]
    simp only [count, kept.committees _ _ atEpoch, kept.domain, same]

/-- An emitted group keeps its facts in a state with the same reads at the epoch of its data. -/
theorem CollectedGroup.transport {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {data : AttestationData} {members : List SingleAttestationPq}
    {a : Attestation preset .pq}
    (group : CollectedGroup config checks s singles data members a)
    (kept : AttesterReadsKept config (computeEpochAtSlot preset data.slot) s t) :
    CollectedGroup config checks t singles data members a := by
  obtain ⟨sameData, nonempty, distinct, eligible, committees, reads, seats, covered, bits,
    committeeBits, signatures⟩ := group
  refine ⟨sameData, nonempty, distinct, fun m mIn => ?_, committees, ?_, seats, covered, bits,
    committeeBits, signatures⟩
  · obtain ⟨mInput, same, r, ok⟩ := eligible m mIn
    refine ⟨mInput, same, r, ?_⟩
    rw [kept.collectCheck_eq (by rw [same])]
    exact ok
  · exact forall₂_imp_mem reads fun i _ c read => by rw [kept.committees _ _ rfl]; exact read

/-- Each emitted group has at most the signature cap of members. -/
theorem CollectedGroups.length_le {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {groups : List (AttestationData × List SingleAttestationPq)}
    {out : Array (Attestation preset .pq)}
    (collected : CollectedGroups config checks state singles attesterSlashings groups out) :
    ∀ g ∈ groups, g.2.length ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  intro g gIn
  refine Nat.le_trans ?_ (Nat.le_of_add_right_le collected.2.1)
  clear collected
  induction groups with
  | nil => cases gIn
  | cons h rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp gIn with rfl | later
    · omega
    · have := ih later
      omega

section Kept

variable {config : Config} {s t : BeaconState preset .pq}

private theorem xmssKeysKept_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : s.setBalance index balance = .ok t) : XmssKeysKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem xmssKeysKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance s index delta = .ok t) : XmssKeysKept s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact xmssKeysKept_setBalance set

private theorem xmssKeysKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance s index delta = .ok t) : XmssKeysKept s t := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact xmssKeysKept_setBalance set

private theorem xmssKeysKept_setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator s index = .ok old) (set : s.setValidator index validator = .ok t)
    (key : validator.keyFields = old.keyFields) : XmssKeysKept s t := by
  rw [setValidator_eq_setValidatorAt] at set
  rw [getValidator_eq_getValidatorAt] at found
  exact validatorKeyFields_setValidatorAt set found key

/-- An exit writes the epochs of the validator, not its keys. -/
private theorem xmssKeysKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) : XmssKeysKept s t := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact XmssKeysKept.refl _
  -- The queue and the registration removal keep the registry, so the read is the same.
  obtain ⟨_, _, queuedEq⟩ := exitEpochAndUpdateChurnAtFork_eq queue
  have first : XmssKeysKept s queued := by rw [queuedEq]; rfl
  have found' : getValidator queued index = .ok validator := by rw [queuedEq]; exact found
  exact first.trans (xmssKeysKept_setValidator found' set rfl)

private theorem xmssKeysKept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config s slashedIndex whistleblowerIndex = .ok t) :
    XmssKeysKept s t := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : XmssKeysKept run.whistleblowerPaid t := by
    rw [done, run.result_writes]
    rfl
  refine (xmssKeysKept_initiateValidatorExit run.exitedOk).trans <|
    ((xmssKeysKept_setValidator run.validatorOk run.markedOk rfl).trans ?_).trans <|
    (xmssKeysKept_decreaseBalance run.loweredOk).trans <|
    (xmssKeysKept_increaseBalance run.raisedOk).trans <|
    (xmssKeysKept_increaseBalance run.whistleblowerPaidOk).trans cancelled
  rfl

/-- A proposer slashing keeps the validator keys. -/
theorem xmssKeysKept_processProposerSlashing {checks : SignatureChecks}
    {slashing : ProposerSlashing .pq}
    (computed : processProposerSlashing config checks s slashing = .ok t) :
    XmssKeysKept s t :=
  xmssKeysKept_slashValidator (slashValidator_of_processProposerSlashing computed)

/-- An attester slashing keeps the validator keys. -/
theorem xmssKeysKept_processAttesterSlashing {checks : SignatureChecks}
    {slashing : AttesterSlashing preset .pq}
    (computed : processAttesterSlashing config checks s slashing = .ok t) :
    XmssKeysKept s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant (fun step => XmssKeysKept s step.1)
    (fun step _ next before ok => ?_)
    (show XmssKeysKept s (s, false).1 from XmssKeysKept.refl s) folded
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact before.trans (run.result_of slashedAny (XmssKeysKept.refl _) fun _ _ slashed =>
    xmssKeysKept_slashValidator slashed)

/-- An attestation keeps the validator keys. -/
theorem xmssKeysKept_processAttestation {checks : SignatureChecks}
    {attestation : Attestation preset .pq} {parentSlot : Slot}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    XmssKeysKept s t := by
  rw [processAttestation_of_altair (by decide)] at computed
  obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
  have last : XmssKeysKept raised t := by
    rw [written]
    rfl
  have flags : ∀ (current : Bool) (participation : EpochParticipation preset .pq),
      XmssKeysKept s (setEpochParticipation s current participation) := by
    intro current participation
    unfold setEpochParticipation
    split <;> rfl
  exact (flags _ _).trans ((xmssKeysKept_increaseBalance raisedOk).trans last)

/-- A fold of steps that keep the validator keys keeps them. -/
theorem XmssKeysKept.foldlM {α ε : Type}
    {step : BeaconState preset .pq → α → Except ε (BeaconState preset .pq)}
    (kept : ∀ s x s', step s x = .ok s' → XmssKeysKept s s') {items : List α}
    (computed : items.foldlM step s = .ok t) : XmssKeysKept s t :=
  foldlM_ok_invariant (fun u => XmssKeysKept s u)
    (fun u x u' before ok => before.trans (kept u x u' ok)) (XmssKeysKept.refl s) computed

/-- The slashings and a prefix of the attestations of a block keep the validator keys.

So the state before operations and the input of the next attestation have the same ones. -/
theorem xmssKeysKept_operationsPrefix {checks : SignatureChecks} {parentSlot : Slot}
    {proposerSlashings : List (ProposerSlashing .pq)}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {attestations : List (Attestation preset .pq)} {u v : BeaconState preset .pq}
    (proposers : proposerSlashings.foldlM (processProposerSlashing config checks) s = .ok u)
    (attesters : attesterSlashings.foldlM (processAttesterSlashing config checks) u = .ok v)
    (earlier : attestations.foldlM (processAttestation config checks · parentSlot ·) v = .ok t) :
    XmssKeysKept s t :=
  (XmssKeysKept.foldlM (fun _ _ _ ok => xmssKeysKept_processProposerSlashing ok)
    proposers).trans <|
  (XmssKeysKept.foldlM (fun _ _ _ ok => xmssKeysKept_processAttesterSlashing ok)
    attesters).trans <|
  XmssKeysKept.foldlM (fun _ _ _ ok => xmssKeysKept_processAttestation ok) earlier

end Kept

end EthLib.Consensus
