module

public import EthLib.Consensus.Proofs.Gossip.Crossing
public import EthLib.Consensus.Proofs.Transition.SigningContextKept
public import EthLib.Consensus.Proofs.Transition.ValidatorVrfKeys
import EthLib.Consensus.Proofs.Transition.AttesterSlashingEpoch

/-!
# Proofs: slashings signed with a key of another branch

At the switch one branch can give a validator its registered leanXMSS key, and another branch not.

The other branch then gives the key derived from its BLS key, as the Izar fork text notes.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The failing signature -/

/-- One signature of an indexed attestation fails under the key that a state gives its signer. -/
def SignerFails (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (attestation : IndexedAttestation preset .pq) : Prop :=
  -- The signer at position `i` names `index`, and its signature is `signature`.
  ∃ (i : Nat) (index : ValidatorIndex) (signature : XMSSSignature) (validator : Validator)
    (signingRoot : Root),
    attestation.attestingIndices.data[i]? = some index ∧
      (attestation.signature.xmss (by decide)).data[i]? = some signature ∧
      -- The state holds the validator of that index.
      state.validators.data[index.toNat]? = some validator ∧
      -- The state gives the data this signing root.
      signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER attestation.data.target.epoch
        attestation.data = .ok signingRoot ∧
      -- The signature fails under the key of that validator in the state.
      checks.xmssVerify validator.xmssPubkey (pqSigningMessage signingRoot) signature = false

/-- The signature of a header fails under the key that a state gives its proposer. -/
def ProposerFails (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (signed : SignedBeaconBlockHeader .pq) : Prop :=
  ∃ (proposer : Validator) (signingRoot : Root),
    -- The state holds the proposer.
    state.validators.data[signed.message.proposerIndex.toNat]? = some proposer ∧
      -- The state gives the header this signing root.
      signingRootAtEpoch config state DOMAIN_BEACON_PROPOSER
        (computeEpochAtSlot preset signed.message.slot) signed.message = .ok signingRoot ∧
      -- The signature fails under the key of the proposer in the state.
      checks.xmssVerify proposer.xmssPubkey (pqSigningMessage signingRoot)
        (signed.xmssSignature (by decide)) = false

/-- An indexed attestation with a failing signature is not valid. -/
private theorem isValidIndexedAttestation_ne_true_of_signerFails {state : BeaconState preset .pq}
    {attestation : IndexedAttestation preset .pq}
    (fails : SignerFails config checks state attestation) :
    isValidIndexedAttestation config checks state attestation ≠ .ok true := by
  intro valid
  obtain ⟨i, index, signature, validator, signingRoot, named, signed, held, rooted, failed⟩ := fails
  have pq : Fork.pq ≤ Fork.pq := Nat.le_refl _
  simp only [isValidIndexedAttestation, pq, ↓reduceDIte] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  split at valid
  · simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok] at valid
    obtain ⟨domain, domained, root, computed, all⟩ := valid
    -- The signing root of the witness is the one that the check computes.
    have same : root = signingRoot := by
      simpa [signingRootAtEpoch, domained, computed, Except.mapError, bind, Except.bind]
        using rooted
    subst same
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp named
    obtain ⟨signedInside, rfl⟩ := Array.getElem?_eq_some_iff.mp signed
    have passed := allM_eq_ok_true_iff.mp all ⟨i, by simpa using inside⟩ (List.mem_finRange _)
    simp [getValidator, held, failed, liftAccessor, Except.mapError, bind, Except.bind, pure,
      Except.pure] at passed
  · simp [pure, Except.pure] at valid

/-- With each index in the registry, an attestation that is not valid gives false, not an error. -/
private theorem isValidIndexedAttestation_eq_false {state : BeaconState preset .pq}
    {attestation : IndexedAttestation preset .pq}
    (inRange : indicesInRange state attestation = true)
    (invalid : isValidIndexedAttestation config checks state attestation ≠ .ok true) :
    isValidIndexedAttestation config checks state attestation = .ok false := by
  obtain ⟨valid, computed⟩ := isValidIndexedAttestation_total (config := config) (checks := checks)
    (attestation := attestation) (state := state)
    (by simpa only [indicesInRange, List.all_eq_true, decide_eq_true_eq] using inRange)
  cases valid
  · exact computed
  · exact absurd computed invalid

/-- The check of a header always gives a value, and gives false on a failing signature. -/
private theorem isValidHeaderSignature_total (state : BeaconState preset .pq)
    (pubkey : Cryptography.Bls.BLSPubkey) (index : ValidatorIndex)
    (signed : SignedBeaconBlockHeader .pq) :
    ∃ valid, isValidHeaderSignature config checks state pubkey index signed = .ok valid := by
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_BEACON_PROPOSER
    (some (computeEpochAtSlot preset signed.message.slot))
  obtain ⟨root, rooted⟩ := computeSigningRoot_total signed.message
    (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  simp [isValidHeaderSignature, isValidForkSignatureAtSlot, isValidForkSignatureAtEpoch,
    signingRootAtEpoch, domained, rooted, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem isValidHeaderSignature_of_proposerFails {state : BeaconState preset .pq}
    {pubkey : Cryptography.Bls.BLSPubkey} {signed : SignedBeaconBlockHeader .pq}
    (fails : ProposerFails config checks state signed) :
    isValidHeaderSignature config checks state pubkey signed.message.proposerIndex signed =
      .ok false := by
  obtain ⟨proposer, root, held, rooted, failed⟩ := fails
  have izar : Fork.izar ≤ Fork.pq := by decide
  simp [isValidHeaderSignature, isValidForkSignatureAtSlot, isValidForkSignatureAtEpoch, rooted,
    getValidatorXmssPubkey, held, failed, izar, bind, Except.bind, pure, Except.pure]

/-- A check that rejects or goes on to a rejection ends in a rejection. -/
private theorem reject_of_rejectUnless {ε : Type} {condition : Bool} {reason : String}
    {next : Unit → Except ε ValidationResult}
    (later : condition = true → ∃ reason, next () = .ok (.reject reason)) :
    ∃ other, (rejectUnless condition reason).andThenM next = .ok (.reject other) := by
  cases condition
  · exact ⟨reason, by simp [rejectUnless, andThenM, pure, Except.pure]⟩
  · simpa [rejectUnless, andThenM] using later rfl

/-- The structure check of an indexed attestation accepts or rejects. -/
private theorem reject_of_structure {ε : Type} {number : Nat}
    {attestation : IndexedAttestation preset .pq} {next : Unit → Except ε ValidationResult}
    (later : ∃ reason, next () = .ok (.reject reason)) :
    ∃ reason, (indexedAttestationStructure (by decide) number attestation).andThenM next =
      .ok (.reject reason) := by
  cases outcome : indexedAttestationStructure (by decide) number attestation with
  | accept => simpa [andThenM] using later
  | reject reason => exact ⟨reason, rfl⟩
  | ignore reason =>
    -- No step of the structure check ignores.
    simp only [indexedAttestationStructure, rejectUnless_andThen] at outcome
    repeat' split at outcome
    all_goals first | cases outcome | exact absurd outcome rejectUnless_ne_ignore

/-! ## Gossip -/

namespace CrossingView

variable {view : CrossingView preset} {seen : Seen} {currentTimeMs : UInt64}

/-- An attester slashing with an attestation that is not valid in the head state is rejected. -/
private theorem attesterSlashing_reject {slashing : AttesterSlashing preset .pq}
    {state : BeaconState preset .pq}
    -- The topic is open at that time.
    (clock : attesterSlashingsOpen config view.izar currentTimeMs = .ok true)
    -- Some validator named by both attestations has no attester slashing seen.
    (fresh : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) = true)
    -- The head state of the receiver is `state`.
    (stateOf : view.headState config = .ok state)
    -- With both index checks passed, one of the two attestations is not valid.
    (invalid : indicesInRange state slashing.attestation1 = true →
      indicesInRange state slashing.attestation2 = true →
      isValidIndexedAttestation config checks state slashing.attestation1 ≠ .ok true ∨
        isValidIndexedAttestation config checks state slashing.attestation2 ≠ .ok true) :
    -- The receiver rejects the slashing.
    ∃ reason, view.validateAttesterSlashing config checks seen slashing currentTimeMs =
      .ok (.reject reason) := by
  unfold validateAttesterSlashing
  simp only [clock, stateOf, fresh, bind, Except.bind, ignoreUnless, ↓reduceIte, accept_andThenM]
  refine reject_of_rejectUnless fun _ => reject_of_rejectUnless fun _ =>
    reject_of_rejectUnless fun range1 => reject_of_rejectUnless fun range2 =>
    reject_of_structure (reject_of_structure (reject_of_rejectUnless fun _ => ?_))
  obtain ⟨valid1, first⟩ := isValidIndexedAttestation_total (config := config) (checks := checks)
    (state := state) (attestation := slashing.attestation1)
    (by simpa only [indicesInRange, List.all_eq_true, decide_eq_true_eq] using range1)
  simp only [first, Except.mapError]
  refine reject_of_rejectUnless fun passed => ?_
  subst passed
  -- The first attestation is valid, so the second one is not.
  have second := isValidIndexedAttestation_eq_false range2
    ((invalid range1 range2).resolve_left (absurd first))
  exact ⟨_, by simp [second, rejectUnless, pure, Except.pure]; rfl⟩

/-- **Gossip rejects an attester slashing with a signature that fails under the receiver's key.**

An earlier check can reject it first, so the reason is left open.

The Izar networking specification checks it in the head state, §`attester_slashing`. -/
theorem attesterSlashing_reject_of_signerFails {slashing : AttesterSlashing preset .pq}
    {state : BeaconState preset .pq}
    -- The topic is open at that time.
    (clock : attesterSlashingsOpen config view.izar currentTimeMs = .ok true)
    -- Some validator named by both attestations has no attester slashing seen.
    (fresh : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) = true)
    -- The head state of the receiver is `state`.
    (stateOf : view.headState config = .ok state)
    -- A signature of one of the two attestations fails under the key in `state`.
    (fails : SignerFails config checks state slashing.attestation1 ∨
      SignerFails config checks state slashing.attestation2) :
    -- The receiver rejects the slashing.
    ∃ reason, view.validateAttesterSlashing config checks seen slashing currentTimeMs =
      .ok (.reject reason) := by
  refine attesterSlashing_reject clock fresh stateOf fun _ _ => ?_
  exact fails.imp isValidIndexedAttestation_ne_true_of_signerFails
    isValidIndexedAttestation_ne_true_of_signerFails

/-- **Gossip rejects a proposer slashing with a signature that fails under the receiver's key.**

An earlier check can reject it first, so the reason is left open.

The Izar networking specification checks it in the head state, §`proposer_slashing`. -/
theorem proposerSlashing_reject_of_proposerFails {slashing : ProposerSlashing .pq}
    {state : BeaconState preset .pq}
    -- No proposer slashing of that proposer was seen.
    (fresh : slashing.signedHeader1.message.proposerIndex ∉ seen.proposerSlashingIndices)
    -- The head state of the receiver is `state`.
    (stateOf : view.headState config = .ok state)
    -- The signature of one of the two headers fails under the key in `state`.
    (fails : ProposerFails config checks state slashing.signedHeader1 ∨
      ProposerFails config checks state slashing.signedHeader2) :
    -- The receiver rejects the slashing.
    ∃ reason, view.validateProposerSlashing config checks seen slashing =
      .ok (.reject reason) := by
  unfold validateProposerSlashing
  simp only [seenKeys_contains_eq_false.mpr fresh, stateOf, bind, Except.bind, Bool.not_false,
    ignoreUnless, ↓reduceIte, accept_andThenM]
  refine reject_of_rejectUnless fun _ => reject_of_rejectUnless fun sameProposer =>
    reject_of_rejectUnless fun _ => ?_
  cases state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? with
  | none => exact ⟨_, rfl⟩
  | some proposer =>
    refine reject_of_rejectUnless fun _ => ?_
    obtain ⟨valid1, first⟩ := isValidHeaderSignature_total (config := config) (checks := checks)
      state proposer.pubkey slashing.signedHeader1.message.proposerIndex slashing.signedHeader1
    simp only [first]
    refine reject_of_rejectUnless fun passed => ?_
    subst passed
    rcases fails with fails | fails
    · -- The first header is valid here, so its signature does not fail.
      rw [isValidHeaderSignature_of_proposerFails fails] at first
      cases first
    · -- The two headers name one proposer.
      rw [beq_iff_eq.mp sameProposer, isValidHeaderSignature_of_proposerFails fails]
      exact ⟨_, rfl⟩

/-- **Gossip rejects an attester slashing that names a validator outside the receiver's state.** -/
theorem attesterSlashing_reject_of_unknownSigner {slashing : AttesterSlashing preset .pq}
    {state : BeaconState preset .pq} {index : ValidatorIndex}
    -- The topic is open at that time.
    (clock : attesterSlashingsOpen config view.izar currentTimeMs = .ok true)
    -- Some validator named by both attestations has no attester slashing seen.
    (fresh : (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) = true)
    -- The head state of the receiver is `state`.
    (stateOf : view.headState config = .ok state)
    -- One of the two attestations names `index`.
    (named : index ∈ slashing.attestation1.attestingIndices.data ∨
      index ∈ slashing.attestation2.attestingIndices.data)
    -- The state holds no validator of that index.
    (outside : state.validators.data.size ≤ index.toNat) :
    -- The receiver rejects the slashing.
    ∃ reason, view.validateAttesterSlashing config checks seen slashing currentTimeMs =
      .ok (.reject reason) := by
  refine attesterSlashing_reject clock fresh stateOf fun range1 range2 => ?_
  simp only [indicesInRange, List.all_eq_true, decide_eq_true_eq, Array.mem_toList_iff]
    at range1 range2
  -- The index would be in the registry.
  rcases named with named | named
  · exact absurd (range1 index named) (Nat.not_lt_of_le outside)
  · exact absurd (range2 index named) (Nat.not_lt_of_le outside)

/-- **An attester slashing that a node accepts names only validators of its head state.** -/
theorem signers_inside_of_attesterSlashing_accept {slashing : AttesterSlashing preset .pq}
    -- The node accepts the slashing.
    (accepted : view.validateAttesterSlashing config checks seen slashing currentTimeMs =
      .ok accept) :
    -- The node has a head state
    ∃ state, view.headState config = .ok state ∧
      -- that holds every validator that one of the two attestations names.
      ∀ index : ValidatorIndex, index ∈ slashing.attestation1.attestingIndices.data ∨
        index ∈ slashing.attestation2.attestingIndices.data →
          index.toNat < state.validators.data.size := by
  unfold validateAttesterSlashing at accepted
  obtain ⟨opened, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨state, stateOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨range1, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨range2, -⟩ := andThenM_eq_ok_accept.mp accepted
  refine ⟨state, stateOf, fun index named => ?_⟩
  simp only [rejectUnless_eq_accept, indicesInRange, List.all_eq_true, decide_eq_true_eq,
    Array.mem_toList_iff] at range1 range2
  exact named.elim (range1 index) (range2 index)

/-- **Gossip rejects a proposer slashing of a validator outside the receiver's state.** -/
theorem proposerSlashing_reject_of_unknownProposer {slashing : ProposerSlashing .pq}
    {state : BeaconState preset .pq}
    -- No proposer slashing of that proposer was seen.
    (fresh : slashing.signedHeader1.message.proposerIndex ∉ seen.proposerSlashingIndices)
    -- The head state of the receiver is `state`.
    (stateOf : view.headState config = .ok state)
    -- The state holds no validator of the index of the proposer.
    (outside : state.validators.data.size ≤ slashing.signedHeader1.message.proposerIndex.toNat) :
    -- The receiver rejects the slashing.
    ∃ reason, view.validateProposerSlashing config checks seen slashing =
      .ok (.reject reason) := by
  unfold validateProposerSlashing
  simp only [seenKeys_contains_eq_false.mpr fresh, stateOf, bind, Except.bind, Bool.not_false,
    ignoreUnless, ↓reduceIte, accept_andThenM, Array.getElem?_eq_none outside]
  exact reject_of_rejectUnless fun _ => reject_of_rejectUnless fun _ =>
    reject_of_rejectUnless fun _ => ⟨_, rfl⟩

end CrossingView

/-! ## Blocks -/

/-- A state that an attester slashing gives shows that both attestations are valid. -/
private theorem valid_of_processAttesterSlashing {state after : BeaconState preset .pq}
    {slashing : AttesterSlashing preset .pq}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    isValidIndexedAttestation config checks state slashing.attestation1 = .ok true ∧
      isValidIndexedAttestation config checks state slashing.attestation2 = .ok true := by
  unfold processAttesterSlashing at computed
  obtain ⟨-, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨valid1, first, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, passed1, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨valid2, second, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, passed2, -⟩ := bind_ok_iff.mp computed
  exact ⟨ensure_ok_iff.mp passed1 ▸ first, ensure_ok_iff.mp passed2 ▸ second⟩

/-- A header that a state checks without error has no failing signature there. -/
private theorem not_proposerFails_of_checkHeaderSignature {state : BeaconState preset .pq}
    {pubkey : Cryptography.Bls.BLSPubkey} {signed : SignedBeaconBlockHeader .pq} {done : Unit}
    (checked : checkHeaderSignature config checks state pubkey signed = .ok done) :
    ¬ ProposerFails config checks state signed := by
  rintro ⟨proposer, root, held, rooted, failed⟩
  unfold checkHeaderSignature at checked
  obtain ⟨domain, domained, checked⟩ := bind_ok_iff.mp checked
  obtain ⟨signingRoot, computed, checked⟩ := bind_ok_iff.mp checked
  rw [liftAccessor_ok] at domained
  rw [liftSsz_ok] at computed
  -- The signing root of the witness is the one that the check computes.
  have same : signingRoot = root := by
    simpa [signingRootAtEpoch, domained, computed, Except.mapError, bind, Except.bind] using rooted
  subst same
  have izar : Fork.izar ≤ Fork.pq := by decide
  have passed := ensure_ok_iff.mp checked
  simp [getValidatorXmssPubkey, held, failed, izar] at passed

/-- A state that a proposer slashing gives shows that it holds the proposer and both signatures. -/
private theorem valid_of_processProposerSlashing {state after : BeaconState preset .pq}
    {slashing : ProposerSlashing .pq}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    slashing.signedHeader1.message.proposerIndex.toNat < state.validators.data.size ∧
      ¬ ProposerFails config checks state slashing.signedHeader1 ∧
      ¬ ProposerFails config checks state slashing.signedHeader2 := by
  unfold processProposerSlashing at computed
  obtain ⟨-, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨proposer, found, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨-, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, first, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, second, -⟩ := bind_ok_iff.mp computed
  exact ⟨(Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp (liftAccessor_ok.mp found))).1,
    not_proposerFails_of_checkHeaderSignature first,
    not_proposerFails_of_checkHeaderSignature second⟩

/-- **The operation gives no state for an attester slashing with a signature that fails there.**

`state` is the state that the operation reads inside the block, not the state of the parent.

Phase 0 `process_attester_slashing` asserts it, and the Izar check of a vote reads the key. -/
theorem processAttesterSlashing_ne_ok_of_signerFails {state after : BeaconState preset .pq}
    {slashing : AttesterSlashing preset .pq}
    -- A signature of one of the two attestations fails under the key in `state`.
    (fails : SignerFails config checks state slashing.attestation1 ∨
      SignerFails config checks state slashing.attestation2) :
    -- The operation gives no state.
    processAttesterSlashing config checks state slashing ≠ .ok after := by
  intro computed
  obtain ⟨valid1, valid2⟩ := valid_of_processAttesterSlashing computed
  rcases fails with fails | fails
  · exact isValidIndexedAttestation_ne_true_of_signerFails fails valid1
  · exact isValidIndexedAttestation_ne_true_of_signerFails fails valid2

/-- **The operation gives no state for a proposer slashing with a signature that fails there.**

`state` is the state that the operation reads inside the block, not the state of the parent.

The Izar beacon chain specification asserts it, §`process_proposer_slashing`. -/
theorem processProposerSlashing_ne_ok_of_proposerFails {state after : BeaconState preset .pq}
    {slashing : ProposerSlashing .pq}
    -- The signature of one of the two headers fails under the key in `state`.
    (fails : ProposerFails config checks state slashing.signedHeader1 ∨
      ProposerFails config checks state slashing.signedHeader2) :
    -- The operation gives no state.
    processProposerSlashing config checks state slashing ≠ .ok after := by
  intro computed
  obtain ⟨-, valid1, valid2⟩ := valid_of_processProposerSlashing computed
  exact fails.elim valid1 valid2

/-- **The operation gives no state for an attester slashing with a signer outside its state.** -/
theorem processAttesterSlashing_ne_ok_of_unknownSigner {state after : BeaconState preset .pq}
    {slashing : AttesterSlashing preset .pq} {index : ValidatorIndex}
    -- One of the two attestations names `index`.
    (named : index ∈ slashing.attestation1.attestingIndices.data ∨
      index ∈ slashing.attestation2.attestingIndices.data)
    -- The state holds no validator of that index.
    (outside : state.validators.data.size ≤ index.toNat) :
    -- The operation gives no state.
    processAttesterSlashing config checks state slashing ≠ .ok after := by
  intro computed
  obtain ⟨valid1, valid2⟩ := valid_of_processAttesterSlashing computed
  -- A valid attestation names only validators of the registry.
  rcases named with named | named
  · exact Nat.not_lt_of_le outside
      (isValidIndexedAttestation_lt_size valid1 index (Array.mem_toList_iff.mpr named))
  · exact Nat.not_lt_of_le outside
      (isValidIndexedAttestation_lt_size valid2 index (Array.mem_toList_iff.mpr named))

/-- **The operation gives no state for a proposer slashing of a validator outside its state.** -/
theorem processProposerSlashing_ne_ok_of_unknownProposer {state after : BeaconState preset .pq}
    {slashing : ProposerSlashing .pq}
    -- The state holds no validator of the index of the proposer.
    (outside : state.validators.data.size ≤ slashing.signedHeader1.message.proposerIndex.toNat) :
    -- The operation gives no state.
    processProposerSlashing config checks state slashing ≠ .ok after :=
  fun computed => Nat.not_lt_of_le outside (valid_of_processProposerSlashing computed).1

/-! ## Validators of a common Izar state -/

/-- A run between two Izar states keeps the signing domain and the leanXMSS key of a validator. -/
private theorem reads_of_run {common after : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, common⟩ ⟨.pq, after⟩) :
    after.forkVersions = common.forkVersions ∧
      after.genesisValidatorsRoot = common.genesisValidatorsRoot ∧
      ∀ index : ValidatorIndex, index.toNat < common.validators.data.size →
        ∃ early late, common.validators.data[index.toNat]? = some early ∧
          after.validators.data[index.toNat]? = some late ∧ late.xmssPubkey = early.xmssPubkey := by
  have context := SigningContextKept.of_chainSteps run.chainSteps
  refine ⟨context.forkVersions, context.genesisValidatorsRoot, fun index inside => ?_⟩
  have held := Array.getElem?_eq_getElem inside
  obtain ⟨late, found, same, -⟩ :=
    run.validator_xmssPubkey_vrfRoot_fixed (.inr (Nat.le_refl _)) held
  exact ⟨_, late, held, found, same⟩

/-- **Branches that extend one Izar state check a vote alike when that state holds every signer.**

It speaks of the signature check, not of the whole verdict on a slashing.

A validator that is not in the common state is outside this theorem. -/
theorem isValidIndexedAttestation_eq_of_common {common one other : BeaconState preset .pq}
    {attestation : IndexedAttestation preset .pq}
    -- The state of each branch follows from the common Izar state.
    (runOne : Run config checks ⟨.pq, common⟩ ⟨.pq, one⟩)
    (runOther : Run config checks ⟨.pq, common⟩ ⟨.pq, other⟩)
    -- The common state holds every signer.
    (inside : ∀ index ∈ attestation.attestingIndices.data,
      index.toNat < common.validators.data.size) :
    -- The check of the attestation gives one result on both branches.
    isValidIndexedAttestation config checks one attestation =
      isValidIndexedAttestation config checks other attestation := by
  obtain ⟨versionsOne, rootOne, keysOne⟩ := reads_of_run runOne
  obtain ⟨versionsOther, rootOther, keysOther⟩ := reads_of_run runOther
  have pq : Fork.pq ≤ Fork.pq := Nat.le_refl _
  simp only [isValidIndexedAttestation, pq, ↓reduceDIte, getDomain, Option.getD_some, versionsOne,
    versionsOther, rootOne, rootOther]
  split
  · rfl
  split
  · congr 1; funext domain; congr 1; funext root; congr 1; funext i
    -- The signer has one key in both registries.
    have member := inside _ (Array.mem_toList_iff.mp (List.getElem_mem i.isLt))
    obtain ⟨early, lateOne, held, foundOne, sameOne⟩ := keysOne _ member
    obtain ⟨early', lateOther, held', foundOther, sameOther⟩ := keysOther _ member
    rw [held, Option.some.injEq] at held'
    subst held'
    simp only [Fin.getElem_fin, getValidator, foundOne, foundOther, liftAccessor, Except.mapError,
      bind, Except.bind, sameOne, sameOther]
  · rfl

/-- **Branches that extend one Izar state check a header of a proposer in that state alike.** -/
theorem isValidHeaderSignature_eq_of_common {common one other : BeaconState preset .pq}
    {signed : SignedBeaconBlockHeader .pq}
    {blsOne blsOther : Cryptography.Bls.BLSPubkey}
    -- The state of each branch follows from the common Izar state.
    (runOne : Run config checks ⟨.pq, common⟩ ⟨.pq, one⟩)
    (runOther : Run config checks ⟨.pq, common⟩ ⟨.pq, other⟩)
    -- The common state holds the proposer.
    (inside : signed.message.proposerIndex.toNat < common.validators.data.size) :
    -- The check of the header gives one result on both branches, whatever the BLS keys.
    isValidHeaderSignature config checks one blsOne signed.message.proposerIndex signed =
      isValidHeaderSignature config checks other blsOther signed.message.proposerIndex signed := by
  obtain ⟨versionsOne, rootOne, keysOne⟩ := reads_of_run runOne
  obtain ⟨versionsOther, rootOther, keysOther⟩ := reads_of_run runOther
  obtain ⟨early, lateOne, held, foundOne, sameOne⟩ := keysOne _ inside
  obtain ⟨early', lateOther, held', foundOther, sameOther⟩ := keysOther _ inside
  rw [held, Option.some.injEq] at held'
  subst held'
  have izar : Fork.izar ≤ Fork.pq := by decide
  simp only [isValidHeaderSignature, isValidForkSignatureAtSlot, isValidForkSignatureAtEpoch,
    signingRootAtEpoch, getDomain, Option.getD_some, versionsOne, versionsOther, rootOne, rootOther,
    izar, ↓reduceDIte, getValidatorXmssPubkey, foundOne, foundOther, sameOne, sameOther]

end EthLib.Consensus
