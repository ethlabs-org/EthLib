module

public import EthLib.Consensus.Proofs.Containers.Attestation
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Genesis

/-!
# Proofs: the validator keys along a chain

A chain of beacon states runs from the genesis state, one step at a time.

A step never overwrites the public key of a validator.

So the public keys before a step are a prefix of the keys after it.

Keys that are distinct before a step are distinct after it.

An indexed attestation stays valid at a fork whose bound fits it, with the same keys and domain.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A validator keeps its public key at its position when the keys of the registry grow by suffix.

The two states may be at different forks. -/
theorem validators_getElem?_of_validatorKeys_prefix {post : Fork}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : validatorKeys state <+: validatorKeys after) {i : Nat} {old : Validator}
    (found : state.validators.data[i]? = some old) :
    ∃ current, after.validators.data[i]? = some current ∧ current.pubkey = old.pubkey := by
  obtain ⟨inside, oldEq⟩ := Array.getElem?_eq_some_iff.mp found
  have small : i < (validatorKeys state).length := by simpa [validatorKeys] using inside
  have afterSmall : i < after.validators.data.size := by
    simpa [validatorKeys] using Nat.lt_of_lt_of_le small kept.length_le
  refine ⟨after.validators.data[i], by simp [afterSmall], ?_⟩
  have same := kept.getElem small
  simpa [validatorKeys, oldEq] using same.symm

/-- A validator keeps its key fields at its position when those of the registry grow by suffix.

The two states may be at different forks. -/
theorem validators_getElem?_of_validatorKeyFields_prefix {post : Fork}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : validatorKeyFields state <+: validatorKeyFields after) {i : Nat} {old : Validator}
    (found : state.validators.data[i]? = some old) :
    ∃ current, after.validators.data[i]? = some current ∧ current.keyFields = old.keyFields := by
  obtain ⟨inside, oldEq⟩ := Array.getElem?_eq_some_iff.mp found
  have small : i < (validatorKeyFields state).length := by simpa [validatorKeyFields] using inside
  have afterSmall : i < after.validators.data.size := by
    simpa [validatorKeyFields] using Nat.lt_of_lt_of_le small kept.length_le
  refine ⟨after.validators.data[i], by simp [afterSmall], ?_⟩
  have same := kept.getElem small
  simpa [validatorKeyFields, oldEq] using same.symm

/-- From Heze, a validator keeps its XMSS key when the key fields of the registry grow by suffix. -/
theorem getValidatorXmssPubkey_eq_of_keyFields_prefix {state after : BeaconState preset fork}
    (kept : validatorKeyFields state <+: validatorKeyFields after) (heze : .hegota ≤ fork)
    {index : ValidatorIndex} (inside : index.toNat < state.validators.data.size) :
    getValidatorXmssPubkey after heze index = getValidatorXmssPubkey state heze index := by
  obtain ⟨current, found, same⟩ := validators_getElem?_of_validatorKeyFields_prefix kept
    (Array.getElem?_eq_getElem inside)
  unfold getValidatorXmssPubkey
  rw [found, Array.getElem?_eq_getElem inside]
  exact congrArg (fun fields => fields.2.1) same

/-- A list that passes a check passes a second one, if each item that passes the first does. -/
private theorem allM_ok_true_mono {ε α : Type} {first second : α → Except ε Bool} :
    ∀ items : List α,
      (∀ item ∈ items, first item = .ok true → second item = .ok true) →
      items.allM first = .ok true → items.allM second = .ok true
  | [], _, _ => List.allM_nil
  | item :: rest, each, passed => by
    rw [List.allM_cons] at passed ⊢
    cases checked : first item with
    | error e => simp [checked, bind, Except.bind] at passed
    | ok result =>
      cases result
      · simp [checked, bind, Except.bind, pure, Except.pure] at passed
      · rw [each item (List.mem_cons_self ..) checked]
        rw [checked] at passed
        exact allM_ok_true_mono rest
          (fun other member => each other (List.mem_cons_of_mem _ member)) passed

/-- Each signer names one public key in two states when the second keeps the key that it reads. -/
private theorem signerPubkeys_eq
    -- A second fork, a state of each fork, and an indexed attestation.
    {post : Fork}
    {one : BeaconState preset fork} {other : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- Each signer names in the other state the key that it names in the first.
    (keys : ∀ index ∈ indexed.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator other index = .ok current ∧ current.pubkey = validator.pubkey) :
    -- Each signer reads one key, without error, in either state.
    ∀ index ∈ indexed.attestingIndices.data.toList,
      (Validator.pubkey <$> liftAccessor (getValidator other index)) =
        (Validator.pubkey <$> liftAccessor (getValidator one index)) := by
  intro index member
  -- The signer is in the first registry, since the attestation is valid there.
  obtain ⟨validator, found⟩ : ∃ validator, one.validators.data[index.toNat]? = some validator :=
    ⟨_, Array.getElem?_eq_getElem (isValidIndexedAttestation_lt_size valid index member)⟩
  obtain ⟨current, currentFound, currentKey⟩ :=
    keys index member validator (getValidator_eq_ok_iff.mpr found)
  simp [getValidator_eq_ok_iff.mpr found, currentFound, liftAccessor, Except.mapError,
    Functor.map, Except.map, currentKey]

/-- Before Izar, an attestation valid in one state is valid, carried, in a state of another fork. -/
theorem isValidIndexedAttestation_atFork_of_signerKeys
    -- A second fork, a state of each fork, and an indexed attestation.
    {post : Fork}
    {one : BeaconState preset fork} {other : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    -- Both forks are before Izar, where the signature is one aggregate BLS signature.
    (before : fork < .izar) (after : post < .izar)
    -- The indices fit the bound of the fork of the other state.
    (fits : indexed.attestingIndices.data.size ≤ maxAttesters preset post)
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- Each signer names in the other state the key that it names in the first.
    (keys : ∀ index ∈ indexed.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator other index = .ok current ∧ current.pubkey = validator.pubkey)
    -- The other state reads the fork version of the first at the target epoch of the data.
    (version : other.forkVersions.versionAt indexed.data.target.epoch =
      one.forkVersions.versionAt indexed.data.target.epoch)
    -- The other state has the genesis validators root of the first.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot) :
    -- The attestation, carried to the other fork, is valid in the other state.
    isValidIndexedAttestation config checks other (indexed.atFork before after fits) =
      .ok true := by
  have read := signerPubkeys_eq valid keys
  have domain : getDomain config other DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
      getDomain config one DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) := by
    simp only [getDomain, Option.getD_some, version, genesisValidatorsRoot]
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt (Nat.lt_trans before (by decide))
  have notIzar : ¬ Fork.izar ≤ fork := Nat.not_le_of_lt before
  have notPqAfter : ¬ Fork.pq ≤ post := Nat.not_le_of_lt (Nat.lt_trans after (by decide))
  have notIzarAfter : ¬ Fork.izar ≤ post := Nat.not_le_of_lt after
  -- The form at the other fork carries the aggregate signature.
  have signature : (indexed.atFork before after fits).signature.bls after =
      indexed.signature.bls before := by
    simp only [IndexedAttestation.atFork, AttestationSignature.bls, AttestationSignature.ofBls]
    exact (cast_cast _ _ _).trans (cast_cast _ _ _)
  unfold isValidIndexedAttestation at valid ⊢
  simp only [notPqAfter, notIzarAfter, ↓reduceDIte, signature]
  simp only [notPq, notIzar, ↓reduceDIte] at valid
  simp only [IndexedAttestation.atFork, bind_pure_comp, Array.mapM_eq_mapM_toList] at valid ⊢
  -- The two reads of the keys agree on every signer, so the two maps agree.
  rw [mapM_congr read, domain]
  exact valid

/-- An indexed attestation stays valid where each signer keeps the key the check reads.

Izar `is_valid_indexed_attestation` checks leanXMSS at the complete fork tag `.pq`.

The intermediate tag `.izar` checks only that each index is in the registry. -/
theorem isValidIndexedAttestation_of_signerKeys
    -- Two states and an indexed attestation.
    {one other : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork}
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- Each signer has in the other state a record with the key that the check reads in the first.
    (keys : ∀ index ∈ indexed.attestingIndices.data.toList, ∀ validator,
      getValidator one index = .ok validator →
        ∃ current, getValidator other index = .ok current ∧
          if .pq ≤ fork then current.xmssPubkey = validator.xmssPubkey
          else if fork < .izar then current.pubkey = validator.pubkey else True)
    -- Only a signature check needs the two inputs to the domain.
    (version : fork ≠ .izar → other.forkVersions.versionAt indexed.data.target.epoch =
      one.forkVersions.versionAt indexed.data.target.epoch)
    -- The two states have one genesis validators root.
    (genesisValidatorsRoot : fork ≠ .izar →
      other.genesisValidatorsRoot = one.genesisValidatorsRoot) :
    -- The attestation is valid in the other state.
    isValidIndexedAttestation config checks other indexed = .ok true := by
  have domain (signed : fork ≠ .izar) :
      getDomain config other DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
      getDomain config one DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) := by
    simp only [getDomain, Option.getD_some, version signed, genesisValidatorsRoot signed]
  by_cases pq : .pq ≤ fork
  · have signed : fork ≠ .izar := by rintro rfl; exact (by decide : ¬Fork.pq ≤ .izar) pq
    simp only [isValidIndexedAttestation, pq, ↓reduceDIte, domain signed] at valid ⊢
    split at valid
    · simp [pure, Except.pure] at valid
    rw [ite_eq_right ‹_›]
    split at valid
    · rename_i size
      rw [dite_eq_left size]
      simp only [bind_ok_iff] at valid ⊢
      obtain ⟨domain, domained, root, rooted, passed⟩ := valid
      refine ⟨domain, domained, root, rooted, allM_ok_true_mono _ (fun i _ checked => ?_) passed⟩
      -- The signer is in both registries, with one registered key.
      have member := List.getElem_mem i.isLt
      simp only [Fin.getElem_fin] at checked ⊢
      obtain ⟨validator, found, checked⟩ := bind_ok_iff.mp checked
      rw [liftAccessor, mapError_ok_iff] at found
      obtain ⟨current, read, same⟩ := keys _ member validator found
      rw [ite_eq_left pq] at same
      simpa only [liftAccessor, read, Except.mapError, bind, Except.bind, same] using checked
    · simp [pure, Except.pure] at valid
  -- At the intermediate tag the check reads only the size of the registry.
  by_cases izar : .izar ≤ fork
  · have inside := isValidIndexedAttestation_lt_size valid
    unfold isValidIndexedAttestation at valid ⊢
    simp only [pq, izar, ↓reduceDIte] at valid ⊢
    split at valid
    · cases valid
    · rw [ite_eq_right ‹_›]
      simp only [pure, Except.pure, Except.ok.injEq, List.all_eq_true, decide_eq_true_eq]
      intro index member
      obtain ⟨_, found, -⟩ := keys index member _ (getValidator_eq_ok_iff.mpr
        (Array.getElem?_eq_getElem (inside index member)))
      exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  have before : fork < .izar := Nat.lt_of_not_le izar
  have signed : fork ≠ .izar := by rintro rfl; exact izar (Nat.le_refl _)
  simp only [pq, before, ↓reduceIte] at keys
  have read := signerPubkeys_eq valid keys
  unfold isValidIndexedAttestation at valid ⊢
  simp only [pq, izar, ↓reduceDIte, bind_pure_comp, Array.mapM_eq_mapM_toList] at valid ⊢
  -- The two reads of the keys agree on every signer, so the two maps agree.
  rw [mapM_congr read, domain signed]
  exact valid

/-- An indexed attestation valid in one state is valid in another state. -/
theorem isValidIndexedAttestation_of_keys
    -- A second fork, two states, a common state of the second fork, and an indexed attestation.
    {post : Fork} {one other : BeaconState preset fork}
    {common : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- The keys of the first registry are a prefix of the keys of the common state.
    (oneKeys : validatorKeys one <+: validatorKeys common)
    -- The keys of the other registry are a prefix of the keys of the common state.
    (otherKeys : validatorKeys other <+: validatorKeys common)
    -- The two states must agree on the fork versions.
    (forkVersions : other.forkVersions = one.forkVersions)
    -- They must also agree on the genesis validators root.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot)
    -- The signers must be in the other registry.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < other.validators.data.size)
    -- From PQ the verifier reads the registered XMSS key of each signer instead.
    (registered : ∀ (pq : .pq ≤ fork), ∀ index ∈ indexed.attestingIndices.data.toList,
      getValidatorXmssPubkey other (Nat.le_trans (by decide) pq) index =
        getValidatorXmssPubkey one (Nat.le_trans (by decide) pq) index) :
    -- The attestation is valid in the other state.
    isValidIndexedAttestation config checks other indexed = .ok true := by
  -- The check reads only the keys of the signers, the fork versions and the genesis root.
  --
  -- The prefixes give BLS key agreement.
  --
  -- At PQ the `registered` premise gives leanXMSS key agreement.
  refine isValidIndexedAttestation_of_signerKeys valid (fun index member validator read => ?_)
    (fun _ => by rw [forkVersions]) (fun _ => genesisValidatorsRoot)
  -- Each signer has the key of the common state at its position, in either state.
  have found := getValidator_eq_ok_iff.mp read
  obtain ⟨w, foundOther⟩ : ∃ w, other.validators.data[index.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem (inside index member)⟩
  obtain ⟨c, foundC, keyC⟩ := validators_getElem?_of_validatorKeys_prefix oneKeys found
  obtain ⟨c', foundC', keyC'⟩ := validators_getElem?_of_validatorKeys_prefix otherKeys foundOther
  rw [foundC, Option.some.injEq] at foundC'
  subst foundC'
  refine ⟨w, getValidator_eq_ok_iff.mpr foundOther, ?_⟩
  split
  · rename_i pq
    simpa only [getValidatorXmssPubkey, found, foundOther] using registered pq index member
  · split
    · exact keyC'.symm.trans keyC
    · trivial

/-- An indexed attestation valid in one state is valid in another state. -/
theorem isValidIndexedAttestation_of_common_keys
    -- A second fork, two states, a common state of the second fork, and an indexed attestation.
    {post : Fork}
    {one other : BeaconState preset fork} {common : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    -- The attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    -- The keys of the common state are a prefix of the keys of the first registry.
    (oneKeys : validatorKeys common <+: validatorKeys one)
    -- The keys of the common state are a prefix of the keys of the other registry.
    (otherKeys : validatorKeys common <+: validatorKeys other)
    -- The two states must agree on the fork versions.
    (forkVersions : other.forkVersions = one.forkVersions)
    -- They must also agree on the genesis validators root.
    (genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot)
    -- The signers must be in the registry of the common state.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size)
    -- From PQ the verifier reads the registered XMSS key of each signer instead.
    (registered : ∀ (pq : .pq ≤ fork), ∀ index ∈ indexed.attestingIndices.data.toList,
      getValidatorXmssPubkey other (Nat.le_trans (by decide) pq) index =
        getValidatorXmssPubkey one (Nat.le_trans (by decide) pq) index) :
    -- The attestation is valid in the other state.
    isValidIndexedAttestation config checks other indexed = .ok true := by
  refine isValidIndexedAttestation_of_signerKeys valid (fun index member validator read => ?_)
    (fun _ => by rw [forkVersions]) (fun _ => genesisValidatorsRoot)
  -- Each signer has the key of the common state at its position, in either state.
  obtain ⟨c, foundC⟩ : ∃ c, common.validators.data[index.toNat]? = some c :=
    ⟨_, Array.getElem?_eq_getElem (inside index member)⟩
  obtain ⟨atOne, foundOne, keyOne⟩ := validators_getElem?_of_validatorKeys_prefix oneKeys foundC
  obtain ⟨atOther, foundOther, keyOther⟩ :=
    validators_getElem?_of_validatorKeys_prefix otherKeys foundC
  rw [getValidator_eq_ok_iff.mp read, Option.some.injEq] at foundOne
  subst foundOne
  refine ⟨atOther, getValidator_eq_ok_iff.mpr foundOther, ?_⟩
  split
  · rename_i pq
    simpa only [getValidatorXmssPubkey, getValidator_eq_ok_iff.mp read, foundOther] using
      registered pq index member
  · split
    · exact keyOther.trans keyOne.symm
    · trivial

/-- One slot keeps the public keys as a prefix, and keeps distinct keys distinct. -/
theorem keys_advanceSlot {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) :
    validatorKeys state <+: validatorKeys after ∧
      (PubkeysDistinct state → PubkeysDistinct after) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have first := frame_processSlot run.cachedOk
  -- The epoch step is justification, which keeps the registry, then an epoch frame.
  have second : validatorKeys run.cached <+: validatorKeys run.epoched ∧
      (PubkeysDistinct run.cached → PubkeysDistinct run.epoched) := by
    obtain ⟨_, epochedOk⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
      have same : validatorKeys justified = validatorKeys run.cached := by
        unfold validatorKeys
        rw [(processJustificationAndFinalization_keeps justifiedOk).2.2.2.2.2.1]
      have kept := frame.toFrame.pubkeysPrefix
      have distinct := frame.toFrame.pubkeysDistinct
      rw [same] at kept
      unfold PubkeysDistinct at distinct
      rw [same] at distinct
      exact ⟨kept, distinct⟩
    · rw [unchanged]
      exact ⟨List.prefix_refl _, id⟩
  exact ⟨first.pubkeysPrefix.trans second.1, second.2 ∘ first.pubkeysDistinct⟩

/-- One slot keeps the key fields of the registry as a prefix. -/
theorem keyFields_advanceSlot {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) :
    validatorKeyFields state <+: validatorKeyFields after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have first := frame_processSlot run.cachedOk
  -- The epoch step is justification, which keeps the registry, then an epoch frame.
  have second : validatorKeyFields run.cached <+: validatorKeyFields run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
    · obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame epochedOk
      have same : validatorKeyFields justified = validatorKeyFields run.cached := by
        unfold validatorKeyFields
        rw [(processJustificationAndFinalization_keeps justifiedOk).2.2.2.2.2.1]
      rw [← same]
      exact frame.toFrame.keyFieldsPrefix
    · rw [unchanged]
      exact List.prefix_refl _
  exact first.keyFieldsPrefix.trans second

/-- One step of a chain that does not cross into Izar keeps the public keys as a prefix.

It keeps distinct keys distinct.

A step that reaches Izar rewrites every key field, so it keeps neither. -/
theorem keys_chainStep {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (within : IzarUncrossed forked.fork after.fork) :
    validatorKeys forked.state <+: validatorKeys after.state ∧
      (PubkeysDistinct forked.state → PubkeysDistinct after.state) := by
  -- The prefix and the distinct keys hold for slots, epochs, blocks and upgrades.
  --
  -- Each of them must not cross into Izar.
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- Each upgrade before Izar is an upgrade frame that carries the keys.
    --
    -- The upgrade from Izar to PQ carries the registry.
    obtain ⟨kept, distinct⟩ :=
      processUpgrades_induction_within_izar (forked := ⟨forked.fork, advanced⟩)
      (property := fun upgraded =>
        validatorKeys advanced <+: validatorKeys upgraded.state ∧
          (PubkeysDistinct advanced → PubkeysDistinct upgraded.state))
      (fun holds stepOk crossing => by
        rcases crossing with early | late
        · have frame := upgradeFrame_upgradeNext stepOk
          exact ⟨holds.1.trans (frame.pubkeysPrefix early), frame.pubkeysDistinct early ∘ holds.2⟩
        · have same := upgradeNext_validators_of_izar_le stepOk late
          unfold PubkeysDistinct validatorKeys
          rw [same]
          exact holds)
      ⟨List.prefix_refl _, id⟩ upgraded within
    obtain ⟨first, firstDistinct⟩ := keys_advanceSlot advancedOk
    exact ⟨first.trans kept, distinct ∘ firstDistinct⟩
  | block engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    -- A deposit to a key that a validator has adds no validator.
    --
    -- A deposit to a key that no validator has adds at most one validator.
    --
    -- That validator goes at the end of the registry, with that key.
    --
    -- A deposit with an invalid signature adds none.
    --
    -- From Heze, a pending deposit to a new key with BLS withdrawal credentials adds none.
    --
    -- Before Electra a block credits a deposit at once.
    --
    -- From Electra a block registers a new key with no balance and queues the deposit.
    --
    -- A pending deposit, applied at an epoch, then raises a balance or adds a validator.
    have frame := frame_processBlock blockOk
    exact ⟨frame.pubkeysPrefix, frame.pubkeysDistinct⟩

/-- Along a run of steps of a chain, the public keys of the first state are a prefix of the last.

Keys that are distinct in the first state are distinct in the last.

So a chain from a later state keeps its keys distinct when they are distinct in that state.

The run must not cross into Izar: it ends before Izar or starts at Izar. -/
theorem validatorKeys_prefix_and_distinct_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (within : IzarUncrossed first.fork last.fork) :
    validatorKeys first.state <+: validatorKeys last.state ∧
      (PubkeysDistinct first.state → PubkeysDistinct last.state) := by
  induction steps with
  | refl => exact ⟨List.prefix_refl _, id⟩
  | @tail middle last steps step more =>
    -- The fork never goes back along the run, so each step stays on one side of Izar.
    obtain ⟨before, stepWithin⟩ :=
      within_izar_split (fork_le_of_chainSteps steps) step.fork_le within
    obtain ⟨kept, distinct⟩ := keys_chainStep step stepWithin
    obtain ⟨keptBefore, distinctBefore⟩ := more before
    exact ⟨keptBefore.trans kept, distinct ∘ distinctBefore⟩

/-- Along a chain, a registered validator keeps its public key at its index. -/
theorem getValidator_pubkey_of_chainSteps {first last : ForkedBeaconState preset}
    -- A chain of steps from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The chain ends before Izar or starts at Izar, so it does not cross the upgrade.
    (within : IzarUncrossed first.fork last.fork)
    {index : ValidatorIndex} {validator : Validator}
    -- The validator is in the registry of `first`.
    (found : getValidator first.state index = .ok validator) :
    -- The registry of `last` holds a validator with the same key at the index.
    (·.pubkey) <$> getValidator last.state index = .ok validator.pubkey := by
  obtain ⟨kept, keptFound, same⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps steps within).1
    (getValidator_eq_ok_iff.mp found)
  rw [getValidator_eq_ok_iff.mpr keptFound, map_ok, same]

/-- Along a chain from genesis, the keys of the validators stay a prefix and stay distinct. -/
theorem validatorKeys_prefix_and_distinct_of_genesis_chainSteps
    -- The hash and the time of the Eth1 block, and the deposits.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis state and a state reached from it.
    {genesis : BeaconState preset fork} {last : ForkedBeaconState preset}
    -- The fork is Phase 0, the only fork at which the specification defines genesis.
    {phase0 : fork = .phase0}
    -- The genesis state is built from the Eth1 block and the deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- Steps of a chain take the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last)
    (early : last.fork < .izar) :
    -- The keys of the genesis registry are a prefix of the keys of `last`.
    validatorKeys genesis <+: validatorKeys last.state ∧
      -- No two validators of `last` share a key.
      PubkeysDistinct last.state := by
  have before := lt_altair_of_phase0 phase0
  obtain ⟨genesisTime, bodyRoot, _, root, frame, rfl⟩ :=
    initializeBeaconStateFromEth1_frame initialized
  -- The empty state before the deposits has no validator, so no two share a key.
  have empty : PubkeysDistinct (emptyGenesisState (preset := preset) config before genesisTime
      eth1BlockHash deposits.size.toUInt64 bodyRoot) := by
    simp [PubkeysDistinct, validatorKeys, emptyGenesisState]
  -- The genesis state has distinct keys, since it is built from the empty registry by deposits.
  have distinct := frame.pubkeysDistinct empty
  obtain ⟨kept, carried⟩ := validatorKeys_prefix_and_distinct_of_chainSteps steps (.inl early)
  exact ⟨kept, carried distinct⟩

/-- The key at a registry position, or the default key past the end. -/
def keyAt (state : BeaconState preset fork) (i : Nat) : Cryptography.Bls.BLSPubkey :=
  ((state.validators.data[i]?).map (·.pubkey)).getD default

end EthLib.Consensus
