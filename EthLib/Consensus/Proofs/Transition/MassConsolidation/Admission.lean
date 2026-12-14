module

public import EthLib.Consensus.Proofs.Transition.RegistrationOwners
import EthLib.Base.Proofs.Uint64
import Mathlib.Data.List.Nodup

/-!
# Admission of a registration request, from Heze until PQ

See `process_validator_pq_registration_request` (heze/beacon-chain.md:726–799 at 89dee62f9).

Once the source passes the checks that read the validators, the stored registrations decide.

An accepted request writes the entry of its source (`store`), and a rejected one changes nothing.

With distinct owners, that write changes no entry of another validator (`mem_store`).

Acceptance (`admits`) asks a consolidation for zero data and threshold, and a target self-entry.

It never reads a slot, and every accepted write takes the current slot, even over an equal entry.

So order within a payload matters when the target holds no self-entry yet.

Then a consolidation is stored only after the target's self-registration (`order`).
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {fork : Fork}

/-- Whether the stored registrations admit a request of `source` that names `target`.

A self-registration needs data whose first 36 bytes no other self-registration holds.

A consolidation needs zero data and threshold, no pending source, and a target self-entry. -/
def admits (entries : Array ValidatorPQRegistration) (pending : Bool)
    (source target : ValidatorIndex) (pqData : Vector UInt8 72) (threshold : UInt16) : Bool :=
  if source == target then
    !entries.any fun r => r.validatorIndex != source && !isConsolidationEntry r &&
      pqKey r.pqData == pqKey pqData
  else
    pqData == Vector.replicate 72 0 && threshold == 0 && !pending &&
      entries.any fun r => r.validatorIndex == target && r.targetIndex == target

/-- Write `item` over the entry of its owner, or append it when the owner has none. -/
def store (entries : Array ValidatorPQRegistration) (item : ValidatorPQRegistration) :
    Array ValidatorPQRegistration :=
  match entries.findFinIdx? (·.validatorIndex == item.validatorIndex) with
  | some found => entries.set found item
  | none => entries.push item

/-- The stored registrations after a request of `source` with fields that the guards read.

An admitted request writes the source's entry with `slot`, and a rejected one keeps every entry. -/
def step (entries : Array ValidatorPQRegistration) (pending : Bool)
    (source target : ValidatorIndex) (pqData : Vector UInt8 72) (threshold : UInt16)
    (slot : Slot) : Array ValidatorPQRegistration :=
  if admits entries pending source target pqData threshold then
    store entries ⟨source, target, pqData, threshold, slot⟩
  else entries

/-- Whether `source` is the target of a pending EIP-7251 consolidation. -/
def pendingTarget (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq)
    (source : ValidatorIndex) : Bool :=
  (state.pendingConsolidations (Nat.le_trans (by decide) heze.1)).data.any
    (·.targetIndex == source)

/-- The checks of a request that read the validators.

Both keys resolve to the indices `source` and `target`.

The source has not started to exit, and has execution credentials whose address sent the request.

They read no registration, so a registration write keeps them. -/
def SourceChecked (state : BeaconState preset fork) (request : ValidatorPQRegistrationRequest)
    (source target : ValidatorIndex) : Prop :=
  ∃ p q : Fin state.validators.data.size,
    findValidatorByPubkey state request.sourcePubkey = some p ∧
    findValidatorByPubkey state request.targetPubkey = some q ∧
    Uint64.ofNatChecked p.val = .ok source ∧ Uint64.ofNatChecked q.val = .ok target ∧
    state.validators.data[p].exitEpoch = FAR_FUTURE_EPOCH ∧
    hasExecutionWithdrawalCredential state.validators.data[p] = true ∧
    credentialAddress state.validators.data[p].withdrawalCredentials = request.sourceAddress

/-! ## The request -/

variable {state : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
  {request : ValidatorPQRegistrationRequest} {source target : ValidatorIndex}

/-- The state that a checked request leaves: the source's entry written, or the state itself. -/
abbrev admitted (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq)
    (request : ValidatorPQRegistrationRequest) (source target : ValidatorIndex) :
    BeaconState preset fork :=
  if admits (state.validatorPqRegistrations heze).data (pendingTarget state heze source) source
      target request.pqData request.sweepThreshold then
    { state with validatorPqRegistrations := fun _ =>
        ⟨store (state.validatorPqRegistrations heze).data
          ⟨source, target, request.pqData, request.sweepThreshold, state.slot⟩⟩ }
  else state

/-- After the checks that read the validators, the stored registrations decide the request.

An accepted request writes the source's entry with the current slot; a rejected one is the identity.
-/
theorem request_eq (checked : SourceChecked state request source target) :
    processValidatorPqRegistrationRequest state heze request =
      .ok (admitted state heze request source target) := by
  obtain ⟨p, q, src, tgt, sIndex, tIndex, live, execution, sender⟩ := checked
  unfold processValidatorPqRegistrationRequest admitted admits pendingTarget store
  simp only [src, tgt, sIndex, tIndex, live, execution, sender, liftAccessor, liftArith,
    Except.mapError, bind, Except.bind, pure, Except.pure, beq_self_eq_true, ite_true]
  by_cases same : (source == target) = true
  · simp only [same, ite_true]
    cases (state.validatorPqRegistrations heze).data.any fun r =>
        r.validatorIndex != source && !isConsolidationEntry r &&
          pqKey r.pqData == pqKey request.pqData
      <;> rfl
  · simp only [same]
    cases request.pqData == Vector.replicate 72 0
    · rfl
    · cases request.sweepThreshold == 0
      · rfl
      · cases (state.pendingConsolidations (Nat.le_trans (by decide) heze.1)).data.any
            (·.targetIndex == source)
        · cases (state.validatorPqRegistrations heze).data.any fun r =>
              r.validatorIndex == target && r.targetIndex == target
            <;> rfl
        · rfl

/-- A checked request writes the registrations of `step`, and no other field. -/
theorem admitted_registrations :
    ((admitted state heze request source target).validatorPqRegistrations heze).data =
      step (state.validatorPqRegistrations heze).data (pendingTarget state heze source) source
        target request.pqData request.sweepThreshold state.slot := by
  unfold admitted step
  split <;> rfl

/-- A registration write keeps the validators, so the checks that read them still pass. -/
theorem SourceChecked.admitted {other : ValidatorPQRegistrationRequest} {s t : ValidatorIndex}
    (checked : SourceChecked state other s t) :
    SourceChecked (admitted state heze request source target) other s t := by
  unfold Ranked.admitted
  split
  · exact checked
  · exact checked

/-- A rejected request is the identity. -/
theorem request_rejected (checked : SourceChecked state request source target)
    (rejected : admits (state.validatorPqRegistrations heze).data (pendingTarget state heze source)
      source target request.pqData request.sweepThreshold = false) :
    processValidatorPqRegistrationRequest state heze request = .ok state := by
  rw [request_eq checked]
  simp [rejected]

/-- A consolidation with a nonzero sweep threshold is not admitted, whatever the stored entries. -/
theorem admits_of_threshold_ne_zero {entries : Array ValidatorPQRegistration} {pending : Bool}
    {pqData : Vector UInt8 72} {threshold : UInt16} (apart : source ≠ target)
    (set : threshold ≠ 0) : admits entries pending source target pqData threshold = false := by
  simp [admits, apart, set]

/-- A checked consolidation request with a nonzero sweep threshold is the identity. -/
theorem request_rejected_of_threshold_ne_zero (checked : SourceChecked state request source target)
    (apart : source ≠ target) (set : request.sweepThreshold ≠ 0) :
    processValidatorPqRegistrationRequest state heze request = .ok state :=
  request_rejected checked (admits_of_threshold_ne_zero apart set)

/-! ## The write -/

variable {entries : Array ValidatorPQRegistration} {item r : ValidatorPQRegistration}

/-- Every stored entry after a write is the new item or an entry before it. -/
theorem mem_store_of_mem (member : r ∈ store entries item) : r = item ∨ r ∈ entries := by
  unfold store at member
  split at member
  · exact (Array.mem_or_eq_of_mem_set member).symm
  · exact (Array.mem_push.mp member).symm

/-- With distinct owners, a write replaces the owner's entry wherever it stands. -/
private theorem store_eq_map (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    {found : Fin entries.size}
    (hit : entries.findFinIdx? (·.validatorIndex == item.validatorIndex) = some found) :
    entries.set found item =
      entries.map fun r => if r.validatorIndex == item.validatorIndex then item else r := by
  have same : entries[found.val].validatorIndex = item.validatorIndex :=
    beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp hit).1
  apply Array.ext (by simp)
  intro j inside _
  have bound : j < entries.size := by simpa using inside
  rw [Array.getElem_set, Array.getElem_map]
  split
  · rename_i at_found
    subst at_found
    simp [same]
  · rename_i apart
    have other : entries[j].validatorIndex ≠ item.validatorIndex := by
      intro equal
      apply apart
      have key : (entries.toList.map (·.validatorIndex))[found.val]'(by simp) =
          (entries.toList.map (·.validatorIndex))[j]'(by simpa using bound) := by
        simp only [List.getElem_map, Array.getElem_toList]
        rw [same, equal]
      exact (List.Nodup.getElem_inj_iff distinct).mp key
    simp [other]

/-- With distinct owners, a write changes only the entry of its owner. -/
theorem mem_store (distinct : (entries.toList.map (·.validatorIndex)).Nodup) :
    r ∈ store entries item ↔
      r = item ∨ (r ∈ entries ∧ r.validatorIndex ≠ item.validatorIndex) := by
  unfold store
  split
  · rename_i found hit
    have present : ∃ x ∈ entries, x.validatorIndex = item.validatorIndex :=
      ⟨_, Array.getElem_mem found.isLt, by simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1⟩
    rw [store_eq_map distinct hit, Array.mem_map]
    constructor
    · rintro ⟨x, member, rfl⟩
      by_cases owner : x.validatorIndex = item.validatorIndex
      · simp [owner]
      · simp [owner, member]
    · rintro (rfl | ⟨member, owner⟩)
      · obtain ⟨x, member, owner⟩ := present
        exact ⟨x, member, by simp [owner]⟩
      · exact ⟨r, member, by simp [owner]⟩
  · rename_i miss
    rw [Array.findFinIdx?_eq_none_iff] at miss
    rw [Array.mem_push]
    constructor
    · rintro (member | rfl)
      · exact .inr ⟨member, fun owner => miss r member (by simp [owner])⟩
      · exact .inl rfl
    · rintro (rfl | ⟨member, _⟩)
      · exact .inr rfl
      · exact .inl member

/-- A write keeps the owners distinct. -/
theorem store_nodup (distinct : (entries.toList.map (·.validatorIndex)).Nodup) :
    ((store entries item).toList.map (·.validatorIndex)).Nodup := by
  unfold store
  split
  · rename_i found hit
    rw [store_eq_map distinct hit, Array.toList_map, List.map_map]
    convert distinct using 2
    funext x
    by_cases owner : x.validatorIndex = item.validatorIndex <;> simp [owner]
  · rename_i miss
    rw [Array.findFinIdx?_eq_none_iff] at miss
    rw [Array.toList_push, List.map_append, List.nodup_append]
    refine ⟨distinct, by simp, ?_⟩
    intro a ha b hb
    obtain ⟨x, member, rfl⟩ := List.mem_map.mp ha
    have : b = item.validatorIndex := by simpa using hb
    subst this
    exact fun owner => miss x (Array.mem_toList_iff.mp member) (by simp [owner])

/-- An accepted request writes the source's entry with the current slot and keeps every other one.
-/
theorem request_accepted (checked : SourceChecked state request source target)
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup)
    (accepted : admits (state.validatorPqRegistrations heze).data
      (pendingTarget state heze source) source target request.pqData
      request.sweepThreshold = true) :
    ∃ after, processValidatorPqRegistrationRequest state heze request = .ok after ∧
      ∀ r, r ∈ (after.validatorPqRegistrations heze).data ↔
        r = ⟨source, target, request.pqData, request.sweepThreshold, state.slot⟩ ∨
          (r ∈ (state.validatorPqRegistrations heze).data ∧ r.validatorIndex ≠ source) := by
  refine ⟨_, request_eq checked, fun r => ?_⟩
  simp only [admitted_registrations, step, accepted, ↓reduceIte]
  exact mem_store distinct

/-! ## Acceptance reads no slot -/

/-- Admission reads no slot: rewriting every slot gives the same answer. -/
theorem admits_slots (f : ValidatorPQRegistration → Slot) (pending : Bool)
    (source target : ValidatorIndex) (pqData : Vector UInt8 72) (threshold : UInt16) :
    admits (entries.map fun r => { r with slot := f r }) pending source target pqData threshold =
      admits entries pending source target pqData threshold := by
  simp [admits, isConsolidationEntry]

/-- Even an identical accepted overwrite refreshes the slot: the entry of the older slot is gone.

So a late identical retry can fall after the upgrade's finality cutoff. -/
theorem store_refresh (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    {source target : ValidatorIndex} {pqData : Vector UInt8 72} {threshold : UInt16}
    {old slot : Slot} (later : old ≠ slot) :
    ⟨source, target, pqData, threshold, slot⟩ ∈
        store entries ⟨source, target, pqData, threshold, slot⟩ ∧
      (⟨source, target, pqData, threshold, old⟩ : ValidatorPQRegistration) ∉
        store entries ⟨source, target, pqData, threshold, slot⟩ := by
  rw [mem_store distinct, mem_store distinct]
  simp [later]

/-! ## Order within a payload -/

/-- A write always stores its item, even when owners repeat: it sets the first hit or appends. -/
theorem mem_store_self : item ∈ store entries item := by
  unfold store
  split
  · rename_i found _
    exact Array.mem_iff_getElem.mpr ⟨found, by simp, by simp⟩
  · exact Array.mem_push_self

/-- A source with no entry gets one only when its target self-registers first.

The source has no entry, is no pending target, and sends zero data and threshold.

The target has no self-entry.

Target first: the target's self-registration is admitted, so the consolidation then finds it.

Reverse order: the consolidation finds no self-entry and changes nothing, so the source has none. -/
theorem order {source target : ValidatorIndex} (apart : source ≠ target)
    (fresh : ∀ r ∈ entries, r.validatorIndex ≠ source)
    {pending : Bool} {pqData data : Vector UInt8 72} {threshold level : UInt16} {slot : Slot}
    (zeroed : pqData = Vector.replicate 72 0) (unset : threshold = 0)
    (unmatched : admits entries false source target pqData threshold = false)
    (selfAdmitted : admits entries pending target target data level = true) (p : Bool) :
    (∃ r ∈ step (step entries pending target target data level slot) false source target
        pqData threshold slot, r.validatorIndex = source) ∧
      ¬∃ r ∈ step (step entries false source target pqData threshold slot) p target target
        data level slot, r.validatorIndex = source := by
  constructor
  · let self : ValidatorPQRegistration := ⟨target, target, data, level, slot⟩
    have first : step entries pending target target data level slot = store entries self := by
      simp [step, selfAdmitted, self]
    have matched : admits (store entries self) false source target pqData threshold = true := by
      simp only [admits, beq_iff_eq, apart, ↓reduceIte, zeroed, unset, beq_self_eq_true,
        Bool.not_false, Bool.true_and]
      exact Array.any_eq_true'.mpr ⟨self, mem_store_self, by simp [self]⟩
    refine ⟨⟨source, target, pqData, threshold, slot⟩, ?_, rfl⟩
    rw [first]
    simp only [step, matched, ↓reduceIte]
    exact mem_store_self
  · rintro ⟨r, member, owner⟩
    simp only [step, unmatched, Bool.false_eq_true, ↓reduceIte] at member
    split at member
    · rcases mem_store_of_mem member with rfl | old
      · exact apart owner.symm
      · exact fresh r old owner
    · exact fresh r member owner

/-! ## No loop -/

/-- An admitted write keeps distinct owners and a strict ranking of the stored consolidations.

A consolidation names a self-registered target, which by distinct owners has no outgoing entry.

So `MassConsolidation.Ranked.write` keeps the ranking, and a self-registration only removes edges.
-/
theorem rankedRegistrations_step (held : RankedRegistrations entries) (pending : Bool)
    (source target : ValidatorIndex) (pqData : Vector UInt8 72) (threshold : UInt16)
    (slot : Slot) :
    RankedRegistrations (step entries pending source target pqData threshold slot) := by
  obtain ⟨distinct, ranked⟩ := held
  unfold step
  split
  case isFalse => exact ⟨distinct, ranked⟩
  rename_i accepted
  refine ⟨store_nodup distinct, ?_⟩
  by_cases same : source = target
  · subst same
    refine ranked.remove fun i j ⟨r, member, owner, aim, apart⟩ => ?_
    rcases mem_store_of_mem member with rfl | old
    · exact absurd (owner.symm.trans aim) apart
    · exact ⟨r, old, owner, aim, apart⟩
  · have found : ∃ r ∈ entries, r.validatorIndex = target ∧ r.targetIndex = target := by
      simp only [admits, beq_iff_eq, same, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        Array.any_eq_true'] at accepted
      obtain ⟨_, r, member, owner, aim⟩ := accepted
      exact ⟨r, member, by simpa using owner, by simpa using aim⟩
    obtain ⟨self, selfMember, selfOwner, selfAim⟩ := found
    refine ranked.write same ?_ ?_
    · rintro u ⟨r, member, owner, aim, apart⟩
      have equal := List.inj_on_of_nodup_map distinct (Array.mem_toList_iff.mpr member)
        (Array.mem_toList_iff.mpr selfMember) (owner.trans selfOwner.symm)
      subst equal
      exact apart (selfAim.symm.trans aim)
    · rintro i j ⟨r, member, owner, aim, apart⟩
      rcases mem_store_of_mem member with rfl | old
      · exact .inr ⟨owner.symm, aim.symm⟩
      · exact .inl ⟨r, old, owner, aim, apart⟩

end EthLib.Consensus.MassConsolidation.Ranked
