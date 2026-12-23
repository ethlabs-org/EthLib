module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Genesis

/-!
# Proofs: the validator keys along a chain

A chain of beacon states runs from the genesis state, one step at a time.

A step never overwrites the public key of a validator.

So the public keys before a step are a prefix of the keys after it.

Keys that are distinct before a step are distinct after it.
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

/-- An indexed attestation valid in one state is valid in another state.

The check reads only the keys of the signers, the fork versions and the genesis validators root.

Before Izar both registries must be prefixes of the keys of a common state.

At Izar the check reads only the size of the registry.

From PQ the registered XMSS keys must agree at the indices of the signers.

The signers must be in the other registry.

The two states must agree on the fork versions and the genesis validators root. -/
theorem isValidIndexedAttestation_of_keys {post : Fork} {one other : BeaconState preset fork}
    {common : BeaconState preset post}
    {indexed : IndexedAttestation preset fork}
    (valid : isValidIndexedAttestation config checks one indexed = .ok true)
    (oneKeys : validatorKeys one <+: validatorKeys common)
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
    isValidIndexedAttestation config checks other indexed = .ok true := by
  have domain : getDomain config other DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
      getDomain config one DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) := by
    simp only [getDomain, Option.getD_some, forkVersions, genesisValidatorsRoot]
  by_cases pq : .pq ≤ fork
  · simp only [isValidIndexedAttestation, pq, ↓reduceDIte, domain] at valid ⊢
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
      have same := registered pq _ member
      have inOther := inside _ member
      simp only [Fin.getElem_fin] at checked ⊢
      generalize indexed.attestingIndices.data.toList[i.val] = index at checked same inOther ⊢
      have foundOther := Array.getElem?_eq_getElem inOther
      cases foundOne : one.validators.data[index.toNat]? with
      | none => simp [getValidator, foundOne, liftAccessor, Except.mapError, bind,
          Except.bind] at checked
      | some validator =>
        simp only [getValidatorXmssPubkey, foundOne, foundOther] at same
        simpa [getValidator, foundOne, foundOther, same, liftAccessor, Except.mapError, bind,
          Except.bind, pure, Except.pure] using checked
    · simp [pure, Except.pure] at valid
  -- At Izar the check reads only the size of the registry, which holds the signers.
  by_cases izar : .izar ≤ fork
  · unfold isValidIndexedAttestation at valid ⊢
    simp only [pq, izar, ↓reduceDIte] at valid ⊢
    split at valid
    · cases valid
    · rw [ite_eq_right ‹_›]
      simp only [pure, Except.pure, Except.ok.injEq, List.all_eq_true, decide_eq_true_eq]
      exact inside
  -- Each signer has one key, read in either state.
  have keys : ∀ index ∈ indexed.attestingIndices.data.toList,
      (Validator.pubkey <$> liftAccessor (getValidator other index)) =
        (Validator.pubkey <$> liftAccessor (getValidator one index)) := by
    intro index member
    obtain ⟨pubkeys, -, -, pubkeysOk, -⟩ :=
      isValidIndexedAttestation_signature valid (Nat.lt_of_not_ge izar)
    simp only [bind_pure_comp, Array.mapM_eq_mapM_toList] at pubkeysOk
    obtain ⟨ys, mappedOk⟩ : ∃ ys, indexed.attestingIndices.data.toList.mapM
        (fun index => Validator.pubkey <$> liftAccessor (getValidator one index)) = .ok ys := by
      cases mapped : indexed.attestingIndices.data.toList.mapM
          (fun index => Validator.pubkey <$> liftAccessor (getValidator one index)) with
      | error e =>
        rw [mapped] at pubkeysOk
        cases pubkeysOk
      | ok ys => exact ⟨ys, rfl⟩
    obtain ⟨key, read⟩ := mapM_ok_of_mem mappedOk index member
    obtain ⟨v, found⟩ : ∃ v, one.validators.data[index.toNat]? = some v := by
      cases h : one.validators.data[index.toNat]? with
      | none =>
        simp [getValidator, h, liftAccessor, Except.mapError, Functor.map, Except.map] at read
      | some v => exact ⟨v, rfl⟩
    obtain ⟨w, foundOther⟩ : ∃ w, other.validators.data[index.toNat]? = some w :=
      ⟨_, Array.getElem?_eq_getElem (inside index member)⟩
    obtain ⟨c, foundC, keyC⟩ := validators_getElem?_of_validatorKeys_prefix oneKeys found
    obtain ⟨c', foundC', keyC'⟩ := validators_getElem?_of_validatorKeys_prefix otherKeys foundOther
    rw [foundC, Option.some.injEq] at foundC'
    subst foundC'
    simp [getValidator, found, foundOther, liftAccessor, Except.mapError, Functor.map,
      Except.map, ← keyC, keyC']
  unfold isValidIndexedAttestation at valid ⊢
  simp only [pq, izar, ↓reduceDIte, bind_pure_comp, Array.mapM_eq_mapM_toList] at valid ⊢
  -- The two reads of the keys agree on every signer, so the two maps agree.
  rw [mapM_congr keys, domain]
  exact valid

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
    obtain ⟨_, epochedOk⟩ | ⟨_, unchanged⟩ := epochIfLast_cases run.epochedOk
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
    obtain ⟨_, epochedOk⟩ | ⟨_, unchanged⟩ := epochIfLast_cases run.epochedOk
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

/-- Along a chain from genesis, the public keys of the validators stay a prefix and stay distinct.

The keys of the genesis state, built from deposits, are a prefix of the keys of every state.

The keys of every state of the chain are distinct.

The specification defines genesis only at Phase 0. -/
theorem validatorKeys_prefix_and_distinct_of_genesis_chainSteps
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {genesis : BeaconState preset fork} {last : ForkedBeaconState preset}
    {phase0 : fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last)
    (early : last.fork < .izar) :
    validatorKeys genesis <+: validatorKeys last.state ∧ PubkeysDistinct last.state := by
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
