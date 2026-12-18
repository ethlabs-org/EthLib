module

public import EthLib.Consensus.Transition.ParentPayload
public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Mutators
import Mathlib.Data.List.Nodup

/-!
# Proofs: the PQ registration requests

A PQ registration request that succeeds writes only the registrations of its kind.

So the PQ registration requests of a payload write only the two lists of registrations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A deposit that mismatches its preregistration leaves the state unchanged.

A match removes the preregistration before the deposit joins the queue.

Without a matching key the deposit takes the ordinary append path.

From Izar a request that names a legacy key leaves the state unchanged.

Otherwise its key is `compute_validator_deposit_pubkey` of the request's key and credentials.

Only a successful append gives a post-state on either append path. -/
theorem processDepositRequest_success_iff (electra : .pectra ≤ fork) (request : DepositRequest) :
    processDepositRequest state electra request = .ok after ↔
      let appended := fun (s : BeaconState preset fork) =>
        let recorded := recordDepositRequestsStart s request.index
        ∃ pending, appendWithinLimit (recorded.pendingDeposits electra)
            ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature,
              state.slot⟩ = .ok pending ∧
          { recorded with pendingDeposits := fun _ => pending } = after
      if pq : .izar ≤ fork then
        if isLegacyPubkey request.pubkey.bytes then state = after else
        let key := computeValidatorDepositPubkey request.pubkey.bytes request.withdrawalCredentials
        let entries := (state.validatorPreregistrations pq).data
        match entries.find? (·.pubkey == key) with
        | none => appended state
        | some entry => if preregistrationMatches entry request then
            appended { state with
              validatorPreregistrations := fun _ => ⟨entries.filter (·.pubkey != key)⟩ }
          else state = after
      else appended state := by
  have slot (s : BeaconState preset fork) :
      (recordDepositRequestsStart s request.index).slot = s.slot := by
    unfold recordDepositRequestsStart
    split <;> first | rfl | split <;> rfl
  by_cases pq : .izar ≤ fork
  · cases legacy : isLegacyPubkey request.pubkey.bytes
    · cases found : (state.validatorPreregistrations pq).data.find?
          (·.pubkey == computeValidatorDepositPubkey request.pubkey.bytes
            request.withdrawalCredentials) with
      | none => simp [processDepositRequest, pq, legacy, found, liftAccessor, mapError_ok_iff,
          addPendingDeposit, bind_ok_iff, pure, Except.pure, slot]
      | some entry => cases matchesEntry : preregistrationMatches entry request <;>
          simp [processDepositRequest, pq, legacy, found, matchesEntry, liftAccessor,
            mapError_ok_iff, addPendingDeposit, bind_ok_iff, pure, Except.pure, slot]
    · simp [processDepositRequest, pq, legacy, pure, Except.pure]
  · simp [processDepositRequest, pq, liftAccessor, mapError_ok_iff, addPendingDeposit,
      bind_ok_iff, pure, Except.pure, slot]

/-- **From Izar a deposit request that names a legacy key changes nothing.**

Its amount is not credited, and no deposit joins the queue.

So from Izar only deposits pending at the upgrade name a legacy key. -/
theorem processDepositRequest_of_legacy (electra : .pectra ≤ fork) (pq : .izar ≤ fork)
    {request : DepositRequest} (legacy : isLegacyPubkey request.pubkey.bytes = true) :
    processDepositRequest state electra request = .ok state := by
  simp [processDepositRequest, pq, legacy, pure, Except.pure]

/-- A validator PQ registration request writes only the registrations of validators. -/
theorem processValidatorPqRegistrationRequest_eq {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    ∃ registrations, after = { state with validatorPqRegistrations := registrations } := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- A builder PQ registration request writes only the registrations of builders. -/
theorem processBuilderPqRegistrationRequest_eq {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    ∃ registrations, after = { state with builderPqRegistrations := registrations } := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with new registrations, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- The PQ registration requests of a payload write only the two lists of registrations. -/
theorem processParentPqRegistrations_eq {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after) :
    ∃ validatorRegistrations builderRegistrations, after = { state with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations } := by
  -- The writes of the registrations form a frame that each request keeps.
  let Writes : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    ∃ v b, t = { s with validatorPqRegistrations := v, builderPqRegistrations := b }
  have refl : ∀ s, Writes s s := fun s =>
    ⟨s.validatorPqRegistrations, s.builderPqRegistrations, rfl⟩
  have trans : ∀ {s t u}, Writes s t → Writes t u → Writes s u := by
    rintro _ _ _ ⟨_, _, rfl⟩ ⟨v, b, rfl⟩
    exact ⟨v, b, rfl⟩
  unfold processParentPqRegistrations at computed
  split at computed
  · rename_i heze
    obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
    rw [← Array.foldlM_toList] at validators builders
    have first : Writes state middle := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨v, rfl⟩ := processValidatorPqRegistrationRequest_eq step
      exact ⟨v, s.builderPqRegistrations, rfl⟩) validators
    have second : Writes middle after := foldlM_ok_rel Writes refl trans (fun s _ t step => by
      obtain ⟨b, rfl⟩ := processBuilderPqRegistrationRequest_eq step
      exact ⟨s.validatorPqRegistrations, b, rfl⟩) builders
    exact trans first second
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact refl _

/-- A key outside a list of entries is the key of no entry, when no entry has that key. -/
private theorem key_not_mem {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β} {list : Array α}
    {item : α} (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    keys item ∉ list.toList.map keys := by
  intro mem
  obtain ⟨entry, member, same⟩ := List.mem_map.mp mem
  apply fresh
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨entry, member, by simp [same]⟩

/-- Writing an entry with a fresh key keeps the keys distinct. -/
private theorem nodup_map_set {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {index : Nat} {inside : index < list.size} {item : α}
    (distinct : (list.toList.map keys).Nodup)
    (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    ((list.set index item inside).toList.map keys).Nodup := by
  rw [Array.toList_set, List.map_set]
  exact distinct.set (key_not_mem fresh)

/-- Appending an entry with a fresh key keeps the keys distinct. -/
private theorem nodup_map_push {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {item : α} (distinct : (list.toList.map keys).Nodup)
    (fresh : ¬(list.any fun x => keys x == keys item) = true) :
    ((list.push item).toList.map keys).Nodup := by
  rw [Array.toList_push, List.map_append, List.nodup_append]
  refine ⟨distinct, by simp, fun _ mem _ named => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at named
  exact fun equal => key_not_mem fresh (named ▸ equal ▸ mem)

/-- From Heze, the keys of the validators registered for themselves, in list order.

From spec af30c331f a consolidation's registration holds zero PQ data, so no key. -/
def validatorPqKeys (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .izar) :
    List (XMSSPubkey) :=
  ((state.validatorPqRegistrations heze).data.toList.filter
    (fun r => r.targetIndex == r.validatorIndex)).map (pqKey ·.pqData)

/-- No entry of another owner has the key of an item. -/
private theorem others_fresh {α β γ : Type} [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ]
    {keys : α → β} {owner : α → γ} {list : Array α} {item : α}
    (fresh : ¬(list.any fun x => owner x != owner item && keys x == keys item) = true) :
    ∀ y ∈ list, owner y ≠ owner item → keys y ≠ keys item := by
  intro y member differ same
  apply fresh
  rw [Array.any_eq_true']
  exact ⟨y, member, by simp [differ, same]⟩

/-- Writing an entry over the entry of its owner keeps the kept keys distinct.

This needs that, when the entry is kept, no kept entry of another owner has its key. -/
private theorem nodup_filter_set_others {α β γ : Type} [BEq γ] [LawfulBEq γ] {p : α → Bool}
    {keys : α → β} {owner : α → γ} {list : Array α} {found : Fin list.size} {item : α}
    (distinct : ((list.toList.filter p).map keys).Nodup) (owners : (list.toList.map owner).Nodup)
    (hit : owner list[found] = owner item)
    (fresh : p item = true → ∀ y ∈ list, owner y ≠ owner item → p y = true →
      keys y ≠ keys item) :
    (((list.set found item found.isLt).toList.filter p).map keys).Nodup := by
  -- An entry at another position has another owner.
  have other : ∀ n (inside : n < list.size), n ≠ found.val → owner list[n] ≠ owner item := by
    intro n inside apart equal
    exact apart (owners.eq_of_getElem_eq (by simp [inside]) (by simp)
      (by simp [equal.trans hit.symm]))
  rw [Array.toList_set]
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter] at distinct ⊢
  rw [List.pairwise_iff_getElem] at distinct ⊢
  intro i j hi hj lt
  simp only [List.length_set, Array.length_toList] at hi hj
  simp only [List.getElem_set, Array.getElem_toList]
  split_ifs with fi fj fj
  · omega
  · intro kept keptJ same
    exact fresh kept _ (Array.getElem_mem hj) (other j hj (by omega)) keptJ same.symm
  · intro keptI kept same
    exact fresh kept _ (Array.getElem_mem hi) (other i hi (by omega)) keptI same
  · have both := distinct i j (by simpa using hi) (by simpa using hj) lt
    simp only [Array.getElem_toList] at both
    exact both

/-- Appending an entry whose owner has no entry keeps the kept keys distinct.

This needs that, when the entry is kept, no kept entry has its key. -/
private theorem nodup_filter_push_others {α β γ : Type} [BEq γ] [LawfulBEq γ] {p : α → Bool}
    {keys : α → β} {owner : α → γ} {list : Array α} {item : α}
    (distinct : ((list.toList.filter p).map keys).Nodup)
    (miss : list.findFinIdx? (fun x => owner x == owner item) = none)
    (fresh : p item = true → ∀ y ∈ list, owner y ≠ owner item → p y = true →
      keys y ≠ keys item) :
    (((list.push item).toList.filter p).map keys).Nodup := by
  rw [Array.findFinIdx?_eq_none_iff] at miss
  rw [Array.toList_push, List.filter_append, List.map_append, List.nodup_append]
  refine ⟨distinct, by cases h : p item <;> simp [List.filter, h], fun a inFirst b inSecond => ?_⟩
  obtain ⟨y, inFilter, rfl⟩ := List.mem_map.mp inFirst
  obtain ⟨member, keptY⟩ := List.mem_filter.mp inFilter
  obtain ⟨z, inSingle, rfl⟩ := List.mem_map.mp inSecond
  obtain ⟨single, kept⟩ := List.mem_filter.mp inSingle
  rw [List.mem_singleton] at single
  subst single
  have member := Array.mem_toList_iff.mp member
  exact fresh kept y member (fun equal => miss y member (by simp [equal])) keptY

/-- A validator with no assigned exit and execution credentials, at a checked index. -/
private theorem registeredAt {pos : Fin state.validators.data.size} {idx : UInt64}
    (checked : liftAccessor (liftArith (Uint64.ofNatChecked pos.val)) = .ok idx)
    (stays : (state.validators.data[pos].exitEpoch == FAR_FUTURE_EPOCH) = true)
    (compound : hasExecutionWithdrawalCredential state.validators.data[pos] = true) :
    ∃ v, state.validators.data[idx.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      hasExecutionWithdrawalCredential v = true := by
  have same := (Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp checked))).2
  rw [same]
  exact ⟨_, Array.getElem?_eq_getElem pos.isLt, eq_of_beq stays, compound⟩

/-- **A validator PQ registration request changes nothing or writes one registration.**

The registration names the validator checked by the request.

A self-registration's key is held by no registration of another validator. -/
theorem processValidatorPqRegistrationRequest_cases {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    after = state ∨ ∃ registration : ValidatorPQRegistration,
      after = writeValidatorPqRegistration state heze registration ∧
      (∃ v, state.validators.data[registration.validatorIndex.toNat]? = some v ∧
        v.exitEpoch = FAR_FUTURE_EPOCH ∧ hasExecutionWithdrawalCredential v = true) ∧
      (registration.targetIndex = registration.validatorIndex →
        ¬((state.validatorPqRegistrations heze).data.any fun r =>
          r.validatorIndex != registration.validatorIndex &&
            pqKey r.pqData == pqKey registration.pqData) = true) := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try exact .inl rfl
  -- A self-registration: the request's key is fresh.
  · rename_i _ _ _ _ _ checked stays compound _ _ fresh
    exact .inr ⟨_, rfl, registeredAt checked stays compound, fun _ => fresh⟩
  -- A consolidation names another validator as its target.
  · rename_i _ _ _ _ _ checked stays compound _ _ _ _ _ _ _ _ differ _ _ _
    refine .inr ⟨_, rfl, registeredAt checked stays compound, fun same => ?_⟩
    dsimp only at same
    exact absurd (by rw [same]; exact beq_self_eq_true _) differ

/-- After writing a validator's registration, each registration was there or is the written one. -/
theorem mem_writeValidatorPqRegistration {heze : .hegota ≤ fork ∧ fork < .izar}
    {registration r : ValidatorPQRegistration}
    (member : r ∈ ((writeValidatorPqRegistration state heze registration).validatorPqRegistrations
      heze).data) :
    r ∈ (state.validatorPqRegistrations heze).data ∨ r = registration := by
  unfold writeValidatorPqRegistration at member
  dsimp only at member
  split at member
  · exact Array.mem_or_eq_of_mem_set member
  · exact Array.mem_push.mp member

/-- Writing a validator's registration keeps the keys of self-registrations distinct.

A self-registration needs a key that no self-registration of another validator holds. -/
theorem writeValidatorPqRegistration_keys_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {registration : ValidatorPQRegistration}
    (distinct : (validatorPqKeys state heze).Nodup)
    (indices : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup)
    (fresh : registration.targetIndex = registration.validatorIndex →
      ∀ y ∈ (state.validatorPqRegistrations heze).data,
        y.validatorIndex ≠ registration.validatorIndex → y.targetIndex = y.validatorIndex →
          pqKey y.pqData ≠ pqKey registration.pqData) :
    (validatorPqKeys (writeValidatorPqRegistration state heze registration) heze).Nodup := by
  unfold validatorPqKeys writeValidatorPqRegistration at *
  dsimp only
  split
  · rename_i found hit
    exact nodup_filter_set_others (owner := (·.validatorIndex)) distinct indices
      (by simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1)
      fun kept y member differ keptY => fresh (by simpa using kept) y member differ
        (by simpa using keptY)
  · rename_i miss
    exact nodup_filter_push_others (owner := (·.validatorIndex)) distinct miss
      fun kept y member differ keptY => fresh (by simpa using kept) y member differ
        (by simpa using keptY)

/-- A validator PQ registration request keeps the keys of self-registrations distinct.

So, from registrations with distinct keys, no two validators come to hold the same PQ key.

A consolidation holds no key, so it is not counted. -/
theorem processValidatorPqRegistrationRequest_keys_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (distinct : (validatorPqKeys state heze).Nodup)
    -- A validator may overwrite its own entry, so the owners must be distinct too.
    (indices : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    (validatorPqKeys after heze).Nodup := by
  obtain rfl | ⟨registration, rfl, -, fresh⟩ := processValidatorPqRegistrationRequest_cases computed
  · exact distinct
  exact writeValidatorPqRegistration_keys_nodup distinct indices fun self y member differ _ =>
    others_fresh (keys := fun r : ValidatorPQRegistration => pqKey r.pqData)
      (owner := (·.validatorIndex)) (fresh self) y member differ

/-- A builder PQ registration request keeps the registered data of builders distinct. -/
theorem processBuilderPqRegistrationRequest_data_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup) :
    ((after.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set (keys := fun r : BuilderPQRegistration => r.pqData) distinct ?_
       assumption)
    | (refine nodup_map_push (keys := fun r : BuilderPQRegistration => r.pqData) distinct ?_
       assumption)

/-- Writing an entry over the entry of its owner keeps the owners distinct. -/
private theorem nodup_map_set_found {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {found : Fin list.size} {item : α} (distinct : (list.toList.map keys).Nodup)
    (hit : list.findFinIdx? (fun x => keys x == keys item) = some found) :
    ((list.set found item found.isLt).toList.map keys).Nodup := by
  have same : keys list[found] = keys item := by
    simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1
  have kept : (list.toList.map keys).set found (keys item) = list.toList.map keys := by
    apply List.ext_getElem (by simp)
    intro n _ _
    rw [List.getElem_set]
    split
    · rename_i equal
      subst equal
      simpa using same.symm
    · rfl
  rw [Array.toList_set, List.map_set, kept]
  exact distinct

/-- Appending an entry whose owner has no entry keeps the owners distinct. -/
private theorem nodup_map_push_missing {α β : Type} [BEq β] [LawfulBEq β] {keys : α → β}
    {list : Array α} {item : α} (distinct : (list.toList.map keys).Nodup)
    (miss : list.findFinIdx? (fun x => keys x == keys item) = none) :
    ((list.push item).toList.map keys).Nodup := by
  refine nodup_map_push distinct fun hit => ?_
  rw [Array.findFinIdx?_eq_none_iff] at miss
  obtain ⟨index, inside⟩ := Array.any_iff_exists.mp hit
  exact miss list[index] (Array.getElem_mem inside.2.2.1) inside.2.2.2

/-- Writing a validator's registration keeps at most one registration for each validator. -/
theorem writeValidatorPqRegistration_indices_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {registration : ValidatorPQRegistration}
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    (((writeValidatorPqRegistration state heze registration).validatorPqRegistrations
      heze).data.toList.map (·.validatorIndex)).Nodup := by
  unfold writeValidatorPqRegistration
  dsimp only
  split
  · exact nodup_map_set_found (keys := fun r : ValidatorPQRegistration => r.validatorIndex)
      distinct (by assumption)
  · exact nodup_map_push_missing (keys := fun r : ValidatorPQRegistration => r.validatorIndex)
      distinct (by assumption)

/-- A validator PQ registration request keeps at most one registration for each validator. -/
theorem processValidatorPqRegistrationRequest_indices_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup) :
    ((after.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup := by
  obtain rfl | ⟨_, rfl, -⟩ := processValidatorPqRegistrationRequest_cases computed
  · exact distinct
  exact writeValidatorPqRegistration_indices_nodup distinct

/-- A builder PQ registration request keeps at most one registration for each builder key. -/
theorem processBuilderPqRegistrationRequest_pubkeys_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    (distinct : ((state.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup) :
    ((after.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals try dsimp only
  all_goals first
    | with_reducible exact distinct
    | (refine nodup_map_set_found (keys := fun r : BuilderPQRegistration => r.builderPubkey)
         distinct ?_
       assumption)
    | (refine nodup_map_push_missing (keys := fun r : BuilderPQRegistration => r.builderPubkey)
         distinct ?_
       assumption)

/-- A builder PQ registration request keeps the state, or writes one entry at the slot of the state.

The entry holds the key and the data of the request (spec 621f48f1c).

It replaces the entry of the same key, or joins the end when the key has none. -/
theorem processBuilderPqRegistrationRequest_written {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    after = state ∨ ∃ registrations : Array BuilderPQRegistration,
      after = { state with builderPqRegistrations := fun _ => ⟨registrations⟩ } ∧
      ((∃ found : Fin (state.builderPqRegistrations heze).data.size,
          (state.builderPqRegistrations heze).data[found].builderPubkey = request.builderPubkey ∧
          registrations = (state.builderPqRegistrations heze).data.set found
            ⟨request.builderPubkey, request.pqData, state.slot⟩) ∨
        ((∀ r ∈ (state.builderPqRegistrations heze).data,
            r.builderPubkey ≠ request.builderPubkey) ∧
          registrations = (state.builderPqRegistrations heze).data.push
            ⟨request.builderPubkey, request.pqData, state.slot⟩)) := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals cases computed
  all_goals first
    | exact .inl rfl
    | (rename_i hit
       refine .inr ⟨_, rfl, .inl ⟨_, ?_, rfl⟩⟩
       simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1)
    | (rename_i miss
       refine .inr ⟨_, rfl, .inr ⟨fun r member same => ?_, rfl⟩⟩
       rw [Array.findFinIdx?_eq_none_iff] at miss
       exact miss r member (by simp [same]))

/-- Each entry that a builder PQ registration request writes holds the slot of the state.

So does the entry of an overwrite, and that of an append (spec 621f48f1c). -/
theorem processBuilderPqRegistrationRequest_slot {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after)
    {r : BuilderPQRegistration} (member : r ∈ (after.builderPqRegistrations heze).data)
    (fresh : r ∉ (state.builderPqRegistrations heze).data) : r.slot = state.slot := by
  rcases processBuilderPqRegistrationRequest_written computed with rfl | ⟨_, rfl, written⟩
  · exact absurd member fresh
  · rcases written with ⟨found, -, rfl⟩ | ⟨-, rfl⟩
    · rcases Array.mem_or_eq_of_mem_set (w := found.isLt) member with old | new
      · exact absurd old fresh
      · rw [new]
    · rcases Array.mem_push.mp member with old | new
      · exact absurd old fresh
      · rw [new]

/-- Swap-remove does one of two things.

It keeps every entry, none of which matches, or drops one matching entry and reorders the rest. -/
private theorem swapRemoveRegistration_cases {α : Type} (entries : Array α) (p : α → Bool) :
    (swapRemoveRegistration entries p = entries ∧ ∀ x ∈ entries, p x = false) ∨
      ∃ x, p x = true ∧ ((swapRemoveRegistration entries p).toList ++ [x]).Perm entries.toList := by
  unfold swapRemoveRegistration
  split
  · rename_i none
    rw [Array.findFinIdx?_eq_none_iff] at none
    exact .inl ⟨rfl, fun x mem => by simpa using none x mem⟩
  · rename_i i hit
    refine .inr ⟨entries[i], (Array.findFinIdx?_eq_some_iff.mp hit).1, ?_⟩
    have last : entries.size - 1 < entries.size := by have := i.isLt; omega
    have perm := Array.perm_iff_toList_perm.mp (Array.swap_perm i.isLt last)
    refine List.Perm.trans ?_ perm
    have nonempty : (entries.swap i.val (entries.size - 1) i.isLt last).toList ≠ [] := by
      rw [ne_eq, ← List.length_eq_zero_iff, Array.length_toList, Array.size_swap]
      have := i.isLt
      omega
    have tail : (entries.swap i.val (entries.size - 1) i.isLt last).toList.getLast nonempty =
        entries[i] := by
      rw [List.getLast_eq_getElem]
      simp
    rw [Array.toList_pop, ← tail, List.dropLast_append_getLast]

/-- Swap-remove keeps distinct keys distinct. -/
theorem swapRemoveRegistration_nodup {α β : Type} {entries : Array α} {p : α → Bool}
    {keys : α → β} (distinct : (entries.toList.map keys).Nodup) :
    ((swapRemoveRegistration entries p).toList.map keys).Nodup := by
  obtain ⟨same, _⟩ | ⟨x, _, perm⟩ := swapRemoveRegistration_cases entries p
  · rwa [same]
  have whole := (perm.map keys).nodup_iff.mpr distinct
  rw [List.map_append] at whole
  exact (List.nodup_append.mp whole).1

/-- When the keys are distinct, swap-remove by a key keeps only entries with other keys. -/
theorem mem_swapRemoveRegistration {α β : Type} [BEq β] [LawfulBEq β] {entries : Array α}
    {keys : α → β} {key : β} (distinct : (entries.toList.map keys).Nodup) {r : α}
    (member : r ∈ swapRemoveRegistration entries (keys · == key)) :
    r ∈ entries ∧ keys r ≠ key := by
  obtain ⟨same, none⟩ | ⟨x, hit, perm⟩ := swapRemoveRegistration_cases entries (keys · == key)
  · rw [same] at member
    exact ⟨member, by simpa using none r member⟩
  have inside : r ∈ entries := by
    rw [← Array.mem_toList_iff, ← perm.mem_iff]
    exact List.mem_append_left _ (Array.mem_toList_iff.mpr member)
  refine ⟨inside, fun equal => ?_⟩
  have whole := (perm.map keys).nodup_iff.mpr distinct
  rw [List.map_append] at whole
  exact (List.nodup_append.mp whole).2.2 _ (List.mem_map_of_mem (Array.mem_toList_iff.mpr member))
    _ (List.mem_singleton_self _) (by rw [equal]; exact (beq_iff_eq.mp hit).symm)

/-- Swap-remove by a key keeps every entry with another key. -/
theorem mem_swapRemoveRegistration_of_ne {α β : Type} [BEq β] [LawfulBEq β] {entries : Array α}
    {keys : α → β} {key : β} {r : α} (inside : r ∈ entries) (other : keys r ≠ key) :
    r ∈ swapRemoveRegistration entries (keys · == key) := by
  obtain ⟨same, _⟩ | ⟨x, hit, perm⟩ := swapRemoveRegistration_cases entries (keys · == key)
  · rwa [same]
  -- The removed entry has the key, so `r` is among the entries that stay.
  have moved := perm.mem_iff.mpr (Array.mem_toList_iff.mpr inside)
  rcases List.mem_append.mp moved with kept | removed
  · exact Array.mem_toList_iff.mp kept
  · rw [List.mem_singleton.mp removed] at other
    exact absurd (beq_iff_eq.mp hit) other

/-- Removing the registration of a validator keeps the keys and the owners distinct. -/
theorem removeValidatorPqRegistration_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {index : ValidatorIndex}
    {β : Type} {keys : ValidatorPQRegistration → β}
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map keys).Nodup) :
    (((removeValidatorPqRegistration state index).validatorPqRegistrations heze).data.toList.map
      keys).Nodup :=
  swapRemoveRegistration_nodup distinct

/-- Removing the registration of a builder key keeps the data and the owners distinct. -/
theorem removeBuilderPqRegistration_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {pubkey : Cryptography.Bls.BLSPubkey} {β : Type} {keys : BuilderPQRegistration → β}
    (distinct : ((state.builderPqRegistrations heze).data.toList.map keys).Nodup) :
    (((removeBuilderPqRegistration state pubkey).builderPqRegistrations heze).data.toList.map
      keys).Nodup :=
  swapRemoveRegistration_nodup distinct

/-- Removing the registration of a validator keeps the registered keys distinct. -/
theorem removeValidatorPqRegistration_keys_nodup {heze : .hegota ≤ fork ∧ fork < .izar}
    {index : ValidatorIndex}
    (distinct : (validatorPqKeys state heze).Nodup) :
    (validatorPqKeys (removeValidatorPqRegistration state index) heze).Nodup := by
  unfold validatorPqKeys at distinct ⊢
  dsimp only [removeValidatorPqRegistration]
  obtain ⟨same, _⟩ | ⟨x, _, perm⟩ := swapRemoveRegistration_cases
    (state.validatorPqRegistrations heze).data (·.validatorIndex == index)
  · rwa [same]
  -- The registered keys after it, then possibly that of the removed entry, reorder the old ones.
  have whole := ((perm.filter _).map _).nodup_iff.mpr distinct
  rw [List.filter_append, List.map_append] at whole
  exact (List.nodup_append.mp whole).1

/-- The registrations from Heze hold distinct keys and distinct owners.

For validators the key is the first 32 bytes of the data, and for builders it is all of it. -/
def PqRegistrationsDistinct (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork <
  .izar) : Prop :=
  (validatorPqKeys state heze).Nodup ∧
    ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup ∧
    ((state.builderPqRegistrations heze).data.toList.map (·.pqData)).Nodup ∧
    ((state.builderPqRegistrations heze).data.toList.map (·.builderPubkey)).Nodup

/-- The PQ registration requests of a payload keep the keys and the owners distinct. -/
theorem processParentPqRegistrations_distinct {requests : ExecutionRequests preset fork}
    {heze : .hegota ≤ fork ∧ fork < .izar}
    (computed : processParentPqRegistrations state requests = .ok after)
    (distinct : PqRegistrationsDistinct state heze) : PqRegistrationsDistinct after heze := by
  let Keeps : BeaconState preset fork → BeaconState preset fork → Prop := fun s t =>
    PqRegistrationsDistinct s heze → PqRegistrationsDistinct t heze
  have refl : ∀ s, Keeps s s := fun _ => id
  have trans : ∀ {s t u}, Keeps s t → Keeps t u → Keeps s u := fun one two => two ∘ one
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨middle, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : Keeps state middle := foldlM_ok_rel Keeps refl trans (fun s _ t step held => by
    obtain ⟨keys, indices, data, pubkeys⟩ := held
    obtain ⟨_, rfl⟩ := processValidatorPqRegistrationRequest_eq step
    exact ⟨processValidatorPqRegistrationRequest_keys_nodup step keys indices,
      processValidatorPqRegistrationRequest_indices_nodup step indices, data, pubkeys⟩) validators
  have second : Keeps middle after := foldlM_ok_rel Keeps refl trans (fun s _ t step held => by
    obtain ⟨keys, indices, data, pubkeys⟩ := held
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq step
    exact ⟨keys, indices, processBuilderPqRegistrationRequest_data_nodup step data,
      processBuilderPqRegistrationRequest_pubkeys_nodup step pubkeys⟩) builders
  exact second (first distinct)

/-- Each registration names a validator with execution credentials and no assigned exit.

A theorem that reads only this projection takes it, not the run invariant. -/
def RegisteredValidatorsEligible.Eligible (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) : Prop :=
  ∀ r ∈ (state.validatorPqRegistrations heze).data, ∃ v,
    state.validators.data[r.validatorIndex.toNat]? = some v ∧
    v.exitEpoch = FAR_FUTURE_EPOCH ∧ hasExecutionWithdrawalCredential v = true

/-- Each registration names a validator with execution credentials and no assigned exit.

No two registrations name the same validator.

An exit removes only the first registration of its validator.

So a second registration would survive the exit. -/
def RegisteredValidatorsEligible (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork <
  .izar) : Prop :=
  RegisteredValidatorsEligible.Eligible state heze ∧
  ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup

/-- Each registration names a validator with execution credentials and no assigned exit. -/
theorem RegisteredValidatorsEligible.eligible (held : RegisteredValidatorsEligible state heze) :
    RegisteredValidatorsEligible.Eligible state heze :=
  held.1

/-- The filter of the upgrade to PQ keeps each registration eligible. -/
theorem RegisteredValidatorsEligible.Eligible.removeUnfinalizedPqRegistrations
    {pre : BeaconState preset .hegota}
    (held : RegisteredValidatorsEligible.Eligible pre (by decide)) :
    RegisteredValidatorsEligible.Eligible (removeUnfinalizedPqRegistrations pre) (by decide) :=
  fun r member => held r (Array.mem_filter.mp member).1

/-- No two registrations name the same validator. -/
theorem RegisteredValidatorsEligible.ownersDistinct
    (held : RegisteredValidatorsEligible state heze) :
    ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup :=
  held.2

/-- Both a new registration and a replacement name the validator checked by the request. -/
theorem processValidatorPqRegistrationRequest_eligible {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  refine And.intro ?_
    (processValidatorPqRegistrationRequest_indices_nodup computed held.ownersDistinct)
  obtain rfl | ⟨registration, rfl, named, -⟩ := processValidatorPqRegistrationRequest_cases computed
  · exact held.eligible
  intro r member
  obtain old | rfl := mem_writeValidatorPqRegistration member
  · exact held.eligible _ old
  · exact named

/-- A payload can replace several registrations before processing its builder registrations. -/
theorem processParentPqRegistrations_eligible {heze : .hegota ≤ fork ∧ fork < .izar}
    {requests : ExecutionRequests preset fork}
    (computed : processParentPqRegistrations state requests = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  unfold processParentPqRegistrations at computed
  simp only [heze] at computed
  obtain ⟨mid, validators, builders⟩ := bind_ok_iff.mp computed
  rw [← Array.foldlM_toList] at validators builders
  have first : RegisteredValidatorsEligible mid heze := foldlM_ok_invariant
    (RegisteredValidatorsEligible · heze)
    (fun _ _ _ old ok => processValidatorPqRegistrationRequest_eligible ok old) held validators
  exact foldlM_ok_invariant (RegisteredValidatorsEligible · heze) (fun _ _ _ old ok => by
    obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
    exact old) first builders

/-- A Heze exit removes the registration before writing the validator's exit epoch. -/
theorem initiateValidatorExit_registeredEligible {heze : .hegota ≤ fork ∧ fork < .izar}
    {index : ValidatorIndex}
    {config : Config} (computed : initiateValidatorExit config state index = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact held
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine And.intro (fun r member => ?_)
    (removeValidatorPqRegistration_nodup (state := state) (index := index) held.ownersDistinct)
  change r ∈ swapRemoveRegistration (state.validatorPqRegistrations heze).data
    (·.validatorIndex == index) at member
  -- The validator has at most one registration, and the exit removed it.
  obtain ⟨old, other⟩ := mem_swapRemoveRegistration held.ownersDistinct member
  obtain ⟨v, found, stays, compound⟩ := held.eligible r old
  refine ⟨v, getValidator_eq_ok_iff.mp ?_, stays, compound⟩
  rw [getValidator_putValidator_of_ne inside other]
  exact getValidator_eq_ok_iff.mpr found

/-- From Izar, a preregistration request writes only the preregistrations. -/
theorem processValidatorPreregistrationRequest_eq {pq : .izar ≤ fork}
    {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state pq request = .ok after) :
    ∃ preregistrations, after = { state with validatorPreregistrations := preregistrations } := by
  unfold processValidatorPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  -- Each branch returns the state, or the state with one more preregistration, or fails.
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- From Izar, a builder preregistration request writes only the builder preregistrations. -/
theorem processBuilderPreregistrationRequest_eq {pq : .izar ≤ fork}
    {request : BuilderPreregistrationRequest}
    (computed : processBuilderPreregistrationRequest state pq request = .ok after) :
    ∃ preregistrations, after = { state with builderPreregistrations := preregistrations } := by
  unfold processBuilderPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first | (cases computed; exact ⟨_, rfl⟩) | cases computed

/-- From Izar, an exit request keeps the state or starts an exit. -/
theorem processVoluntaryExitRequest_cases {config : Config} {pq : .izar ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    after = state ∨ ∃ index, initiateValidatorExit config state index = .ok after := by
  unfold processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  split at computed
  -- An unknown key keeps the state.
  case h_2 =>
    cases computed
    exact .inl rfl
  -- The checks keep the state, or the validator starts an ordinary exit.
  repeat' split at computed
  all_goals first
    | (cases computed; exact .inl rfl)
    | cases computed
    | exact .inr ⟨_, (mapError_ok_iff.mp computed)⟩


/-- From Izar, an exit request keeps the state or exits a validator of the registry.

That validator may make a request, which `canRequest` checks. -/
theorem processVoluntaryExitRequest_exits {config : Config} {pq : .izar ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    after = state ∨
      ∃ i v, getValidator state i = .ok v ∧ canRequest config state v = .ok true ∧
        initiateValidatorExit config state i = .ok after := by
  unfold processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals try first
    | (cases computed; done)
    | (cases computed; exact .inl rfl)
  subst_vars
  -- The index converts the position of the validator found.
  have converted := ‹liftAccessor (liftArith (Uint64.ofNatChecked _)) = _›
  simp only [liftAccessor, liftArith, mapError_ok_iff, Uint64.ofNatChecked_ok_iff] at converted
  refine .inr ⟨_, _, getValidator_eq_ok_iff.mpr ?_, ‹canRequest _ _ _ = _›,
    mapError_ok_iff.mp computed⟩
  rw [converted.2]
  exact Array.getElem?_eq_getElem _

end EthLib.Consensus
