module

public import EthLib.Consensus.Proofs.Transition.AttesterSlashingEpoch
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Room
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Signed
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: the valid slashings of an Izar block succeed

The conditions on a slashing are facts that a reader checks on the slashing and on one state.

That state is the one where the slashings of the block start.

A slashing changes only the validators that it slashes, and no key.

So a later slashing stays valid while it names a validator that no earlier one slashes.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset .pq}

/-- Two signed headers of one slashable proposer, for one slot. -/
structure ValidProposerSlashing (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (slashing : ProposerSlashing .pq) : Prop where
  /-- The headers have one slot. -/
  slots : slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot
  /-- They have one proposer. -/
  proposers : slashing.signedHeader1.message.proposerIndex =
    slashing.signedHeader2.message.proposerIndex
  /-- They differ. -/
  differ : slashing.signedHeader1.message ≠ slashing.signedHeader2.message
  /-- The proposer is slashable in the current epoch, and signed both headers. -/
  slashable : ∃ validator,
    getValidator state slashing.signedHeader1.message.proposerIndex = .ok validator ∧
      isSlashableValidator validator (getCurrentEpoch state) = true ∧
      ∀ header ∈ [slashing.signedHeader1, slashing.signedHeader2],
        XmssSigned config checks state validator.xmssPubkey DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset header.message.slot)) header.message
          (header.xmssSignature (by decide))

/-- Sorted indices without repeats, each with its own signature of the data. -/
structure ValidIndexed (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (indexed : IndexedAttestation preset .pq) : Prop where
  /-- There is an index. -/
  nonempty : indexed.attestingIndices.data.toList ≠ []
  /-- The indices strictly increase. -/
  sorted : indexed.attestingIndices.data.toList = sortedSet indexed.attestingIndices.data.toList
  /-- There is one signature for each index. -/
  count : (indexed.signature.xmss (by decide)).data.size = indexed.attestingIndices.data.size
  /-- The signature at each position is that of the validator at that position. -/
  signed : ∀ (position : Nat) (index : ValidatorIndex) (signature : XMSSSignature),
    indexed.attestingIndices.data[position]? = some index →
    (indexed.signature.xmss (by decide)).data[position]? = some signature →
    ∃ validator, getValidator state index = .ok validator ∧
      XmssSigned config checks state validator.xmssPubkey DOMAIN_BEACON_ATTESTER
        (some indexed.data.target.epoch) indexed.data signature

/-- Two attestations that Casper FFG forbids together, signed by a validator still slashable.

`earlier` lists the validators that the slashings before it in the block slash. -/
structure ValidAttesterSlashing (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (earlier : List ValidatorIndex)
    (slashing : AttesterSlashing preset .pq) : Prop where
  /-- The two data are a double vote, or the first surrounds the second. -/
  data : isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true
  /-- The first attestation is signed. -/
  first : ValidIndexed config checks state slashing.attestation1
  /-- So is the second. -/
  second : ValidIndexed config checks state slashing.attestation2
  /-- A validator that signed both is slashable, and no earlier slashing slashes it. -/
  slashable : ∃ index ∈ slashingIndices slashing, index ∉ earlier ∧ ∃ validator,
    getValidator state index = .ok validator ∧
      isSlashableValidator validator (getCurrentEpoch state) = true

/-! ## Proposer slashings -/

/-- A signed header passes the signature check of an Izar state. -/
private theorem checkHeaderSignature_of_signed {signed : SignedBeaconBlockHeader .pq}
    {validator : Validator} {pubkey : Cryptography.Bls.BLSPubkey}
    (found : getValidator state signed.message.proposerIndex = .ok validator)
    (verifies : XmssSigned config checks state validator.xmssPubkey DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot preset signed.message.slot)) signed.message
      (signed.xmssSignature (by decide))) :
    checkHeaderSignature config checks state pubkey signed = .ok () := by
  obtain ⟨domain, root, domainOk, rootOk, verified⟩ := verifies
  have key : getValidatorXmssPubkey state (by decide) signed.message.proposerIndex =
      validator.xmssPubkey := by
    simp only [getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found]
  have izar : Fork.izar ≤ Fork.pq := by decide
  simp [checkHeaderSignature, domainOk, rootOk, izar, key, verified, liftAccessor, liftSsz,
    ensure, Except.mapError, bind, Except.bind]

/-- **A valid proposer slashing succeeds**, in a state with room for slashings. -/
theorem processProposerSlashing_exists_ok_of_valid {slashing : ProposerSlashing .pq}
    (room : SlashingRoom config state)
    (valid : ValidProposerSlashing config checks state slashing) :
    ∃ after, processProposerSlashing config checks state slashing = .ok after := by
  obtain ⟨validator, found, slashable, signed⟩ := valid.slashable
  have fresh : validator.slashed = false := by
    simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
    exact slashable.1.1
  obtain ⟨after, ok⟩ := room.slashValidator_exists_ok (by decide) found fresh
  have first := checkHeaderSignature_of_signed (pubkey := validator.pubkey) found
    (signed _ (by simp))
  have second := checkHeaderSignature_of_signed (pubkey := validator.pubkey)
    (valid.proposers ▸ found) (signed _ (by simp))
  refine ⟨after, ?_⟩
  simp only [processProposerSlashing, valid.slots, ← valid.proposers, valid.differ, found,
    slashable, first, second, ok, ensure, liftAccessor, Except.mapError, bind, Except.bind, ne_eq,
    not_false_eq_true, ↓reduceIte]

/-- An accepted proposer slashing keeps the room for slashings. -/
theorem SlashingRoom.processProposerSlashing {slashing : ProposerSlashing .pq}
    (room : SlashingRoom config state)
    (ok : processProposerSlashing config checks state slashing = .ok after) :
    SlashingRoom config after := by
  obtain ⟨run, rfl⟩ := processProposerSlashing_steps ok
  have slashable := run.slashable
  simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
  exact room.slashValidator run.proposerOk slashable.1.1 run.nextOk

/-! ## The keys and the signatures after a step -/

/-- A validator read before a step that keeps the frame is read after it, with its XMSS key. -/
private theorem getValidator_of_frame (frame : Frame state after) {index : ValidatorIndex}
    {validator : Validator} (found : getValidator state index = .ok validator) :
    ∃ current, getValidator after index = .ok current ∧
      current.xmssPubkey = validator.xmssPubkey := by
  obtain ⟨current, read, same⟩ := validators_getElem?_of_validatorKeyFields_prefix
    frame.keyFieldsPrefix (getValidator_eq_ok_iff.mp found)
  exact ⟨current, getValidator_eq_ok_iff.mpr read, congrArg (fun fields => fields.2.1) same⟩

/-- A signed indexed attestation stays signed after a step that keeps the frame. -/
theorem ValidIndexed.of_frame {indexed : IndexedAttestation preset .pq}
    (valid : ValidIndexed config checks state indexed) (frame : Frame state after) :
    ValidIndexed config checks after indexed := by
  refine ⟨valid.nonempty, valid.sorted, valid.count, fun position index signature atIndex
    atSignature => ?_⟩
  obtain ⟨validator, found, signed⟩ := valid.signed position index signature atIndex atSignature
  obtain ⟨current, read, same⟩ := getValidator_of_frame frame found
  exact ⟨current, read,
    same ▸ signed.of_kept frame.slot frame.forkVersions frame.genesisValidatorsRoot⟩

/-- A valid proposer slashing stays valid after a frame step that keeps its proposer slashable. -/
theorem ValidProposerSlashing.of_frame {slashing : ProposerSlashing .pq}
    (valid : ValidProposerSlashing config checks state slashing) (frame : Frame state after)
    -- The proposer stays slashable in the current epoch.
    (kept : ∀ validator, getValidator after slashing.signedHeader1.message.proposerIndex =
        .ok validator → isSlashableValidator validator (getCurrentEpoch after) = true) :
    ValidProposerSlashing config checks after slashing := by
  obtain ⟨validator, found, -, signed⟩ := valid.slashable
  obtain ⟨current, read, same⟩ := getValidator_of_frame frame found
  exact ⟨valid.slots, valid.proposers, valid.differ, current, read, kept current read,
    fun header member => same ▸ (signed header member).of_kept frame.slot frame.forkVersions
      frame.genesisValidatorsRoot⟩

/-- A valid attester slashing stays valid after a frame step.

The step keeps the validators slashable that it does not add to the earlier ones. -/
theorem ValidAttesterSlashing.of_frame {slashing : AttesterSlashing preset .pq}
    {earlier later : List ValidatorIndex}
    (valid : ValidAttesterSlashing config checks state earlier slashing)
    (frame : Frame state after)
    -- A validator that is not among the earlier ones, and slashable, stays so.
    (kept : ∀ index ∈ slashingIndices slashing, index ∉ earlier → ∀ validator,
      getValidator state index = .ok validator →
        isSlashableValidator validator (getCurrentEpoch state) = true →
          index ∉ later ∧ ∃ current, getValidator after index = .ok current ∧
            isSlashableValidator current (getCurrentEpoch after) = true) :
    ValidAttesterSlashing config checks after later slashing := by
  obtain ⟨index, common, apart, validator, found, slashable⟩ := valid.slashable
  obtain ⟨outside, current, read, still⟩ := kept index common apart validator found slashable
  exact ⟨valid.data, valid.first.of_frame frame, valid.second.of_frame frame,
    index, common, outside, current, read, still⟩

/-! ## The list of proposer slashings -/

/-- An accepted proposer slashing changes no validator other than its proposer. -/
theorem processProposerSlashing_others {slashing : ProposerSlashing .pq}
    (ok : processProposerSlashing config checks state slashing = .ok after)
    {index : ValidatorIndex} (apart : index ≠ slashing.signedHeader1.message.proposerIndex) :
    getValidator after index = getValidator state index := by
  unfold getValidator
  rw [(slashValidator_others (slashValidator_of_processProposerSlashing ok)).2 index.toNat
    fun same => apart (UInt64.toNat_inj.mp same)]

/-- Accepted proposer slashings keep the room, the frame and every validator that none names. -/
theorem foldlM_processProposerSlashing_kept {slashings : List (ProposerSlashing .pq)}
    (room : SlashingRoom config state)
    (ok : slashings.foldlM (processProposerSlashing config checks) state = .ok after) :
    SlashingRoom config after ∧ Frame state after ∧
      ∀ index, index ∉ slashings.map (·.signedHeader1.message.proposerIndex) →
        getValidator after index = getValidator state index := by
  induction slashings generalizing state with
  | nil =>
    cases ok
    exact ⟨room, Frame.refl _, fun _ _ => rfl⟩
  | cons first rest ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, firstOk, restOk⟩ := ok
    obtain ⟨roomed, framed, others⟩ := ih (room.processProposerSlashing firstOk) restOk
    refine ⟨roomed, (frame_processProposerSlashing firstOk).toFrame.trans framed,
      fun index outside => ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or] at outside
    rw [others index outside.2, processProposerSlashing_others firstOk outside.1]

/-- **The valid proposer slashings of a block succeed**, when their proposers are distinct. -/
theorem foldlM_processProposerSlashing_exists_ok_of_valid
    {slashings : List (ProposerSlashing .pq)} (room : SlashingRoom config state)
    -- Each slashing is valid in the state where the first one runs.
    (valid : ∀ slashing ∈ slashings, ValidProposerSlashing config checks state slashing)
    -- No two slash one proposer.
    (apart : (slashings.map (·.signedHeader1.message.proposerIndex)).Nodup) :
    ∃ after, slashings.foldlM (processProposerSlashing config checks) state = .ok after := by
  induction slashings generalizing state with
  | nil => exact ⟨state, rfl⟩
  | cons first rest ih =>
    obtain ⟨middle, firstOk⟩ :=
      processProposerSlashing_exists_ok_of_valid room (valid first List.mem_cons_self)
    obtain ⟨fresh, apart⟩ := List.nodup_cons.mp apart
    have frame := (frame_processProposerSlashing firstOk).toFrame
    obtain ⟨after, restOk⟩ := ih (room.processProposerSlashing firstOk)
      (fun slashing member => by
        have before := valid slashing (List.mem_cons_of_mem _ member)
        refine before.of_frame frame fun validator read => ?_
        obtain ⟨old, found, slashable, -⟩ := before.slashable
        rw [processProposerSlashing_others firstOk fun same =>
          fresh (List.mem_map.mpr ⟨slashing, member, same⟩), found, Except.ok.injEq] at read
        simpa only [← read, getCurrentEpoch, frame.slot] using slashable) apart
    exact ⟨after, by simp only [List.foldlM_cons, firstOk, bind, Except.bind]; exact restOk⟩

/-! ## Attester slashings -/

/-- An indexed attestation that meets the conditions passes the check of an Izar state. -/
theorem ValidIndexed.isValidIndexedAttestation {indexed : IndexedAttestation preset .pq}
    (valid : ValidIndexed config checks state indexed) :
    isValidIndexedAttestation config checks state indexed = .ok true := by
  have pq : Fork.pq ≤ Fork.pq := by decide
  have size : (indexed.signature.xmss pq).data.size =
      indexed.attestingIndices.data.toList.length := by simpa using valid.count
  -- The first signature fixes the domain and the signing root.
  obtain ⟨domain, root, domainOk, rootOk⟩ : ∃ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
        .ok domain ∧ computeSigningRoot indexed.data domain = .ok root := by
    have positive := List.length_pos_iff.mpr valid.nonempty
    have insideIndices : 0 < indexed.attestingIndices.data.size := by simpa using positive
    have insideSignatures : 0 < (indexed.signature.xmss pq).data.size := by omega
    obtain ⟨_, -, domain, root, domainOk, rootOk, -⟩ := valid.signed 0 _ _
      (Array.getElem?_eq_getElem insideIndices) (Array.getElem?_eq_getElem insideSignatures)
    exact ⟨domain, root, domainOk, rootOk⟩
  have shaped : ¬(indexed.attestingIndices.data.toList = [] ∨
      indexed.attestingIndices.data.toList ≠
        sortedSet indexed.attestingIndices.data.toList) := by
    rintro (empty | unsorted)
    · exact valid.nonempty empty
    · exact unsorted valid.sorted
  simp only [EthLib.Consensus.isValidIndexedAttestation]
  rw [ite_eq_right shaped]
  simp only [pq, size, ↓reduceDIte, domainOk, rootOk, liftAccessor, liftSsz, Except.mapError,
    bind, Except.bind]
  -- Each signature verifies in that domain.
  have each : ∀ items : List (Fin indexed.attestingIndices.data.toList.length),
      (items.allM fun i => do
        let validator ← (getValidator state indexed.attestingIndices.data.toList[i]).mapError
          TransitionError.accessor
        return checks.xmssVerify validator.xmssPubkey (pqSigningMessage root)
          ((indexed.signature.xmss pq).data[i.val]'(Nat.lt_of_lt_of_eq i.isLt size.symm))) =
        (.ok true : Except TransitionError Bool) := by
    intro items
    induction items with
    | nil => exact List.allM_nil
    | cons i rest ih =>
      have insideIndices : i.val < indexed.attestingIndices.data.size := by simp
      have insideSignatures : i.val < (indexed.signature.xmss pq).data.size := by
        rw [size]
        exact i.isLt
      obtain ⟨validator, found, _, _, againDomain, againRoot, verified⟩ := valid.signed i.val _ _
        (Array.getElem?_eq_getElem insideIndices) (Array.getElem?_eq_getElem insideSignatures)
      obtain rfl := Except.ok.inj (domainOk.symm.trans againDomain)
      obtain rfl := Except.ok.inj (rootOk.symm.trans againRoot)
      rw [List.allM_cons, ih]
      simp [found, verified, Except.mapError, bind, Except.bind, pure, Except.pure]
  exact each _

/-- Every index of a signed indexed attestation names a validator of the registry. -/
theorem ValidIndexed.inside {indexed : IndexedAttestation preset .pq}
    (valid : ValidIndexed config checks state indexed) {index : ValidatorIndex}
    (member : index ∈ indexed.attestingIndices.data.toList) :
    index.toNat < state.validators.data.size := by
  obtain ⟨position, below, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp member)
  obtain ⟨validator, found, -⟩ := valid.signed position _ _ (Array.getElem?_eq_getElem below)
    (Array.getElem?_eq_getElem (by rw [valid.count]; exact below))
  exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1

/-- An accepted step of an attester slashing keeps the room, the frame and every other validator. -/
private theorem slashIfSlashable_kept {flag flagAfter : Bool} {index : ValidatorIndex}
    (room : SlashingRoom config state)
    (ok : slashIfSlashable config (state, flag) index = .ok (after, flagAfter)) :
    SlashingRoom config after ∧ Frame state after ∧
      ∀ other, other ≠ index → getValidator after other = getValidator state other := by
  obtain ⟨run, ⟨slashable, slashed, -⟩ | ⟨-, rfl, -⟩⟩ := slashIfSlashable_cases ok
  · simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
    refine ⟨room.slashValidator run.validatorOk slashable.1.1 slashed,
      (frame_slashValidator slashed).toFrame, fun other apart => ?_⟩
    unfold getValidator
    rw [(slashValidator_others slashed).2 other.toNat
      fun same => apart (UInt64.toNat_inj.mp same)]
  · exact ⟨room, Frame.refl _, fun _ _ => rfl⟩

/-- Accepted steps of an attester slashing keep the room, the frame and the other validators. -/
private theorem foldlM_slashIfSlashable_kept {indices : List ValidatorIndex}
    {flag flagAfter : Bool} (room : SlashingRoom config state)
    (ok : indices.foldlM (slashIfSlashable config) (state, flag) = .ok (after, flagAfter)) :
    SlashingRoom config after ∧ Frame state after ∧
      ∀ other, other ∉ indices → getValidator after other = getValidator state other := by
  induction indices generalizing state flag with
  | nil =>
    cases ok
    exact ⟨room, Frame.refl _, fun _ _ => rfl⟩
  | cons first rest ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨middle, flagMiddle⟩, firstOk, restOk⟩ := ok
    obtain ⟨roomed, framed, others⟩ := slashIfSlashable_kept room firstOk
    obtain ⟨roomedAfter, framedAfter, othersAfter⟩ := ih roomed restOk
    refine ⟨roomedAfter, framed.trans framedAfter, fun other outside => ?_⟩
    simp only [List.mem_cons, not_or] at outside
    rw [othersAfter other outside.2, others other outside.1]

/-- The steps of an attester slashing succeed over distinct indices of the registry.

They set the flag when one of the validators is slashable before them. -/
private theorem foldlM_slashIfSlashable_exists_ok {indices : List ValidatorIndex} {flag : Bool}
    (room : SlashingRoom config state)
    (inside : ∀ index ∈ indices, index.toNat < state.validators.data.size)
    (distinct : indices.Nodup)
    (some : flag = true ∨ ∃ index ∈ indices, ∃ validator,
      getValidator state index = .ok validator ∧
        isSlashableValidator validator (getCurrentEpoch state) = true) :
    ∃ after, indices.foldlM (slashIfSlashable config) (state, flag) = .ok (after, true) := by
  induction indices generalizing state flag with
  | nil =>
    obtain rfl | ⟨_, absurdMember, _⟩ := some
    · exact ⟨state, rfl⟩
    · cases absurdMember
  | cons first rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    have found := getValidator_eq_ok_iff.mpr
      (Array.getElem?_eq_getElem (inside first List.mem_cons_self))
    generalize state.validators.data[first.toNat]'(inside first List.mem_cons_self) = validator
      at found
    -- The first step succeeds, and it sets the flag when its validator is slashable.
    obtain ⟨middle, flagMiddle, firstOk, sets⟩ : ∃ middle flagMiddle,
        slashIfSlashable config (state, flag) first = .ok (middle, flagMiddle) ∧
          (flag = true ∨ isSlashableValidator validator (getCurrentEpoch state) = true →
            flagMiddle = true) := by
      by_cases slashable : isSlashableValidator validator (getCurrentEpoch state) = true
      · have unslashed := slashable
        simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at unslashed
        obtain ⟨middle, slashed⟩ := room.slashValidator_exists_ok (by decide) found unslashed.1.1
        exact ⟨middle, true, by
          simp [slashIfSlashable, found, slashable, slashed, liftAccessor, Except.mapError, bind,
            Except.bind, pure, Except.pure], fun _ => rfl⟩
      · exact ⟨state, flag, by
          simp [slashIfSlashable, found, slashable, liftAccessor, Except.mapError, bind,
            Except.bind, pure, Except.pure], fun either => either.resolve_right slashable⟩
    obtain ⟨roomed, framed, others⟩ := slashIfSlashable_kept room firstOk
    obtain ⟨after, restOk⟩ := ih roomed
      (fun index member => Nat.lt_of_lt_of_le (inside index (List.mem_cons_of_mem _ member))
        framed.registryGrows) distinct (by
        rcases some with set | ⟨index, member, other, read, slashable⟩
        · exact .inl (sets (.inl set))
        rcases List.mem_cons.mp member with rfl | later
        · rw [found, Except.ok.injEq] at read
          exact .inl (sets (.inr (read ▸ slashable)))
        · refine .inr ⟨index, later, other, ?_, ?_⟩
          · rw [others index fun same => fresh (same ▸ later)]
            exact read
          · simpa only [getCurrentEpoch, framed.slot] using slashable)
    exact ⟨after, by simp only [List.foldlM_cons, firstOk, bind, Except.bind]; exact restOk⟩

/-- **A valid attester slashing succeeds**, in a state with room for slashings. -/
theorem processAttesterSlashing_exists_ok_of_valid {slashing : AttesterSlashing preset .pq}
    {earlier : List ValidatorIndex} (room : SlashingRoom config state)
    (valid : ValidAttesterSlashing config checks state earlier slashing) :
    ∃ after, processAttesterSlashing config checks state slashing = .ok after := by
  obtain ⟨index, common, -, slashable⟩ := valid.slashable
  obtain ⟨after, folded⟩ := foldlM_slashIfSlashable_exists_ok (config := config) (flag := false)
    (indices := slashingIndices slashing) room
    (fun other member => by
      rw [slashingIndices, mem_sortedSet, List.mem_filter] at member
      exact valid.first.inside member.1)
    ((sortedSet_sorted _).imp fun below => UInt64.ne_of_lt below) (.inr ⟨index, common, slashable⟩)
  exact ⟨after, by
    simp only [processAttesterSlashing, valid.data, valid.first.isValidIndexedAttestation,
      valid.second.isValidIndexedAttestation, folded, ensure, bind, Except.bind, pure,
      Except.pure, ↓reduceIte]⟩

/-- An accepted attester slashing keeps the room, the frame and the validators it does not name. -/
theorem processAttesterSlashing_kept {slashing : AttesterSlashing preset .pq}
    (room : SlashingRoom config state)
    (ok : processAttesterSlashing config checks state slashing = .ok after) :
    SlashingRoom config after ∧ Frame state after ∧ ∀ index, index ∉ slashingIndices slashing →
      getValidator after index = getValidator state index :=
  foldlM_slashIfSlashable_kept room (foldlM_slashIfSlashable_of_processAttesterSlashing ok)

/-- Accepted attester slashings keep the room, the frame and every validator that none names. -/
theorem foldlM_processAttesterSlashing_kept {slashings : List (AttesterSlashing preset .pq)}
    (room : SlashingRoom config state)
    (ok : slashings.foldlM (processAttesterSlashing config checks) state = .ok after) :
    SlashingRoom config after ∧ Frame state after ∧
      ∀ index, index ∉ slashings.flatMap slashingIndices →
        getValidator after index = getValidator state index := by
  induction slashings generalizing state with
  | nil =>
    cases ok
    exact ⟨room, Frame.refl _, fun _ _ => rfl⟩
  | cons first rest ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, firstOk, restOk⟩ := ok
    obtain ⟨roomed, framed, others⟩ := processAttesterSlashing_kept room firstOk
    obtain ⟨roomedAfter, framedAfter, othersAfter⟩ := ih roomed restOk
    refine ⟨roomedAfter, framed.trans framedAfter, fun index outside => ?_⟩
    simp only [List.flatMap_cons, List.mem_append, not_or] at outside
    rw [othersAfter index outside.2, others index outside.1]

/-- **The valid attester slashings of a block succeed.**

Each one names a slashable validator that no slashing before it in the block slashes. -/
theorem foldlM_processAttesterSlashing_exists_ok_of_valid
    {slashings : List (AttesterSlashing preset .pq)} {earlier : List ValidatorIndex}
    (room : SlashingRoom config state)
    -- Each is valid in the state where the first one runs, after the earlier slashings.
    (valid : ∀ (position : Nat) (slashing : AttesterSlashing preset .pq),
      slashings[position]? = some slashing → ValidAttesterSlashing config checks state
        (earlier ++ (slashings.take position).flatMap slashingIndices) slashing) :
    ∃ after, slashings.foldlM (processAttesterSlashing config checks) state = .ok after := by
  induction slashings generalizing state earlier with
  | nil => exact ⟨state, rfl⟩
  | cons first rest ih =>
    obtain ⟨middle, firstOk⟩ := processAttesterSlashing_exists_ok_of_valid room (valid 0 first rfl)
    obtain ⟨roomed, framed, others⟩ := processAttesterSlashing_kept room firstOk
    obtain ⟨after, restOk⟩ := ih (earlier := earlier ++ slashingIndices first) roomed
      fun position slashing found => by
        have before := valid (position + 1) slashing (by simpa using found)
        simp only [List.take_succ_cons, List.flatMap_cons, ← List.append_assoc] at before
        refine before.of_frame framed fun index _ outside validator read slashable =>
          ⟨outside, validator, ?_, by simpa only [getCurrentEpoch, framed.slot] using slashable⟩
        simp only [List.mem_append, not_or] at outside
        rw [others index outside.1.2]
        exact read
    exact ⟨after, by simp only [List.foldlM_cons, firstOk, bind, Except.bind]; exact restOk⟩

/-- **All the valid slashings of a block succeed**, the proposer slashings first. -/
theorem slashings_exists_ok_of_valid {proposers : List (ProposerSlashing .pq)}
    {attesters : List (AttesterSlashing preset .pq)} (room : SlashingRoom config state)
    -- Each proposer slashing is valid in the state where the operations start.
    (proposersValid : ∀ slashing ∈ proposers, ValidProposerSlashing config checks state slashing)
    -- No two of them slash one proposer.
    (apart : (proposers.map (·.signedHeader1.message.proposerIndex)).Nodup)
    -- So is each attester slashing, after the slashings before it.
    (attestersValid : ∀ (position : Nat) (slashing : AttesterSlashing preset .pq),
      attesters[position]? = some slashing → ValidAttesterSlashing config checks state
        (proposers.map (·.signedHeader1.message.proposerIndex) ++
          (attesters.take position).flatMap slashingIndices) slashing) :
    ∃ proposed after,
      proposers.foldlM (processProposerSlashing config checks) state = .ok proposed ∧
      attesters.foldlM (processAttesterSlashing config checks) proposed = .ok after ∧
      SlashingRoom config after ∧ Frame state after := by
  obtain ⟨proposed, proposedOk⟩ :=
    foldlM_processProposerSlashing_exists_ok_of_valid room proposersValid apart
  obtain ⟨roomed, framed, others⟩ := foldlM_processProposerSlashing_kept room proposedOk
  obtain ⟨after, attestedOk⟩ := foldlM_processAttesterSlashing_exists_ok_of_valid roomed
    fun position slashing found => (attestersValid position slashing found).of_frame framed
      fun index _ outside validator read slashable =>
        ⟨outside, validator, by
          rw [others index fun member => outside (List.mem_append_left _ member)]
          exact read, by simpa only [getCurrentEpoch, framed.slot] using slashable⟩
  obtain ⟨roomedAfter, framedAfter, -⟩ := foldlM_processAttesterSlashing_kept roomed attestedOk
  exact ⟨proposed, after, proposedOk, attestedOk, roomedAfter, framed.trans framedAfter⟩

end EthLib.Consensus
