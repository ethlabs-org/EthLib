module

public import EthLib.Consensus.BuilderApi
public import EthLib.Consensus.Proofs.Constants
public import EthLib.Consensus.Proofs.Containers.BuilderApi
public import EthLib.Consensus.Proofs.Signing
public import EthLib.Consensus.Transition.Block
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Containers.State

/-!
# Proofs: the Builder API

No domain of a fork equals a domain of the Builder API, at any fork version or validators root.

From Bellatrix to Fulu, a signature over a blinded block is a signature over the full block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- The domain type of registrations and bids sets the bit of the application mask. -/
theorem DOMAIN_APPLICATION_BUILDER_masked :
    DOMAIN_APPLICATION_BUILDER[3] &&& DOMAIN_APPLICATION_MASK[3] ≠ 0 := by
  decide

/-- No domain type of a fork is the domain type of registrations and bids. -/
theorem DOMAIN_APPLICATION_BUILDER_not_mem :
    DOMAIN_APPLICATION_BUILDER ∉ protocolDomainTypes :=
  not_mem_protocolDomainTypes_of_masked 3 DOMAIN_APPLICATION_BUILDER_masked

/-- The domain type of request authentication sets the bit of the application mask. -/
theorem DOMAIN_BUILDER_REQUEST_AUTH_masked :
    DOMAIN_BUILDER_REQUEST_AUTH[3] &&& DOMAIN_APPLICATION_MASK[3] ≠ 0 := by
  decide

/-- No domain type of a fork is the domain type of request authentication. -/
theorem DOMAIN_BUILDER_REQUEST_AUTH_not_mem :
    DOMAIN_BUILDER_REQUEST_AUTH ∉ protocolDomainTypes :=
  not_mem_protocolDomainTypes_of_masked 3 DOMAIN_BUILDER_REQUEST_AUTH_masked

/-- The domain type of request authentication is not the protocol domain type of builders.

The builder specification warns that the two must not be confused. -/
theorem DOMAIN_BUILDER_REQUEST_AUTH_ne_DOMAIN_BEACON_BUILDER :
    DOMAIN_BUILDER_REQUEST_AUTH ≠ DOMAIN_BEACON_BUILDER := by
  decide

/-- The domain type of request authentication is not that of registrations and bids. -/
theorem DOMAIN_BUILDER_REQUEST_AUTH_ne_DOMAIN_APPLICATION_BUILDER :
    DOMAIN_BUILDER_REQUEST_AUTH ≠ DOMAIN_APPLICATION_BUILDER := by
  decide

/-- No domain of a fork is a domain of the Builder API whose type sets a bit of the mask.

This holds whatever the fork version and the validators root of the domain of the fork. -/
theorem builderDomain_ne_of_masked {config : Config} {builderType domainType : DomainType}
    {version : Version} {root : Root} {builder domain : Domain} (i : Fin 4)
    (masked : builderType[i] &&& DOMAIN_APPLICATION_MASK[i] ≠ 0)
    (protocol : domainType ∈ protocolDomainTypes)
    (built : builderDomain config builderType = .ok builder)
    (computed : computeDomain config domainType version root = .ok domain) :
    builder ≠ domain := by
  refine computeDomain_ne (first := builderType) ?_ built computed
  intro same
  exact not_mem_protocolDomainTypes_of_masked i masked (same ▸ protocol)

/-- No domain of a fork is that of registrations and bids, whatever its fork version and chain. -/
theorem builderDomain_ne {config : Config} {domainType : DomainType} {version : Version}
    {root : Root} {builder domain : Domain} (protocol : domainType ∈ protocolDomainTypes)
    (built : builderDomain config = .ok builder)
    (computed : computeDomain config domainType version root = .ok domain) :
    builder ≠ domain :=
  builderDomain_ne_of_masked 3 DOMAIN_APPLICATION_BUILDER_masked protocol built computed

/-- No domain of a fork is the domain of request authentication, whatever its version and chain. -/
theorem builderDomain_requestAuth_ne {config : Config} {domainType : DomainType}
    {version : Version} {root : Root} {auth domain : Domain}
    (protocol : domainType ∈ protocolDomainTypes)
    (built : builderDomain config DOMAIN_BUILDER_REQUEST_AUTH = .ok auth)
    (computed : computeDomain config domainType version root = .ok domain) :
    auth ≠ domain :=
  builderDomain_ne_of_masked 3 DOMAIN_BUILDER_REQUEST_AUTH_masked protocol built computed

/-- The domain of request authentication is never that of registrations and bids.

This holds whatever the fork version and the validators root of the second domain. -/
theorem builderDomain_requestAuth_ne_builderDomain {config : Config} {version : Version}
    {root : Root} {auth domain : Domain}
    (built : builderDomain config DOMAIN_BUILDER_REQUEST_AUTH = .ok auth)
    (computed : computeDomain config DOMAIN_APPLICATION_BUILDER version root = .ok domain) :
    auth ≠ domain :=
  computeDomain_ne DOMAIN_BUILDER_REQUEST_AUTH_ne_DOMAIN_APPLICATION_BUILDER built computed

/-- From Gloas, the execution payment adds at most the proposer's cap to the value of a bid. -/
theorem builderBidValue_le (value executionPayment : Gwei) (preferences : BuilderPreferences) :
    builderBidValue value executionPayment preferences ≤
      value.toNat + preferences.maxExecutionPayment.toNat :=
  Nat.add_le_add_left (Nat.min_le_right _ _) _

/-- An execution payment at or above the cap adds exactly the cap to the value of a bid. -/
theorem builderBidValue_of_cap_le {value executionPayment : Gwei}
    {preferences : BuilderPreferences}
    (above : preferences.maxExecutionPayment.toNat ≤ executionPayment.toNat) :
    builderBidValue value executionPayment preferences =
      value.toNat + preferences.maxExecutionPayment.toNat := by
  rw [builderBidValue, Nat.min_eq_right above]

/-- An execution payment at or below the cap adds itself in full to the value of a bid. -/
theorem builderBidValue_of_le_cap {value executionPayment : Gwei}
    {preferences : BuilderPreferences}
    (below : executionPayment.toNat ≤ preferences.maxExecutionPayment.toNat) :
    builderBidValue value executionPayment preferences = value.toNat + executionPayment.toNat := by
  rw [builderBidValue, Nat.min_eq_left below]

/-- A zero cap leaves the bid valued at its beacon-chain payment alone. -/
theorem builderBidValue_zero_cap (value executionPayment : Gwei) :
    builderBidValue value executionPayment ⟨0⟩ = value.toNat := by
  simp [builderBidValue]

/-- The largest cap counts the execution payment in full, without wrapping the sum. -/
theorem builderBidValue_max_cap (value executionPayment : Gwei) :
    builderBidValue value executionPayment ⟨MAX_EXECUTION_PAYMENT⟩ =
      value.toNat + executionPayment.toNat := by
  apply builderBidValue_of_le_cap
  have max : MAX_EXECUTION_PAYMENT.toNat = 2 ^ 64 - 1 := by decide
  have bound := executionPayment.toNat_lt
  change executionPayment.toNat ≤ MAX_EXECUTION_PAYMENT.toNat
  omega

variable {preset : Preset} {fork : Fork}

/-- The root of a container from the roots of its fields does not read the names of its fields. -/
private theorem summaryRoot_container_names (names names' : List String) (roots : List Bytes) :
    summaryRoot (.container names) roots = summaryRoot (.container names') roots :=
  hashTreeRoot_container_names _ _ _ _

/-- From Bellatrix to Fulu, every body has a blinded form. -/
theorem BeaconBlockBody.blind_total (body : BeaconBlockBody preset fork)
    (range : HasBuilderApi fork) : ∃ blinded, body.blind range = .ok blinded := by
  -- Before Gloas the preset bounds the counts, so the header computes.
  obtain ⟨header, made⟩ := ExecutionPayload.header_total (body.executionPayload range)
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
  exact ⟨_, by rw [BeaconBlockBody.blind, made]; rfl⟩

/-- From Bellatrix to Fulu, every block has a blinded form. -/
theorem BeaconBlock.blind_total (block : BeaconBlock preset fork) (range : HasBuilderApi fork) :
    ∃ blinded, block.blind range = .ok blinded := by
  obtain ⟨body, made⟩ := block.body.blind_total range
  exact ⟨_, by rw [BeaconBlock.blind, made]; rfl⟩

/-- From Bellatrix to Fulu, a blinded body has the root of its body, as a tree before its hash.

The header and the payload have the same root, and every other field is the same. -/
private theorem BeaconBlockBody.root_blind [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {body : BeaconBlockBody preset fork} {range : HasBuilderApi fork}
    {blinded : BlindedBeaconBlockBody preset fork} (made : body.blind range = .ok blinded) :
    SszType.root blinded = SszType.root body := by
  cases made' : (body.executionPayload range).header with
  | error e => simp [BeaconBlockBody.blind, made', bind, Except.bind] at made
  | ok header =>
    simp [BeaconBlockBody.blind, made', bind, Except.bind, pure, Except.pure] at made
    subst made
    have same := ExecutionPayload.hashTreeRoot_header range.2 made'
    obtain ⟨root, rooted⟩ := SszType.hashTreeRoot_total
      (ExecutionPayload.sized_of_lt range.2 (body.executionPayload range))
    rw [rooted, SszType.hashTreeRoot_ok_iff, ← LawfulSszType.root_eq] at same
    rw [SszType.hashTreeRoot_ok_iff, ← LawfulSszType.root_eq, ← same] at rooted
    obtain ⟨bellatrix, gloas⟩ := range
    -- At each fork of the range, both containers list the roots of the same fields.
    cases fork <;> try (first | exact absurd bellatrix (by decide) | exact absurd gloas (by decide))
    all_goals
      change (do summaryRoot _ (← SszFields.roots _)) = (do summaryRoot _ (← SszFields.roots _))
      simp +decide only [SszFields.roots, rooted, dite_true, dite_false]
      exact congrArg (_ >>= ·) (funext fun roots => summaryRoot_container_names _ _ roots)

/-- From Bellatrix to Fulu, a body that unblinds blinds back to the blinded body it came from. -/
theorem BlindedBeaconBlockBody.unblind_blind {body : BlindedBeaconBlockBody preset fork}
    {range : HasBuilderApi fork} {payload : ExecutionPayload preset fork}
    {full : BeaconBlockBody preset fork} (made : body.unblind range payload = .ok full) :
    full.blind range = .ok body := by
  unfold BlindedBeaconBlockBody.unblind at made
  split at made
  · simp at made
  · rename_i header computed
    split at made
    · rename_i same
      simp only [Except.ok.injEq] at made
      subst made
      simp only [BeaconBlockBody.blind, computed, bind, Except.bind, pure, Except.pure]
      cases body
      congr
      funext h
      exact same
    · simp at made

/-- From Bellatrix to Fulu, a blinded body unblinds with the payload of its body, to that body. -/
theorem BeaconBlockBody.blind_unblind {full : BeaconBlockBody preset fork}
    {range : HasBuilderApi fork} {body : BlindedBeaconBlockBody preset fork}
    (made : full.blind range = .ok body) :
    body.unblind range (full.executionPayload range) = .ok full := by
  cases computed : (full.executionPayload range).header with
  | error e => simp [BeaconBlockBody.blind, computed, bind, Except.bind] at made
  | ok header =>
    simp only [BeaconBlockBody.blind, computed, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at made
    subst made
    simp only [BlindedBeaconBlockBody.unblind, computed, ite_true]
    cases full
    congr
    all_goals funext h
    all_goals first
      | exact absurd h (Nat.not_le_of_lt range.2)
      | exact absurd h.1 (Nat.not_le_of_lt range.2)
      | exact absurd h (Nat.not_le_of_lt range.lt_izar)

/-- From Bellatrix to Fulu, a blinded body fails on its header exactly when the payload's differs.
-/
theorem BlindedBeaconBlockBody.unblind_eq_headerMismatch_iff
    {body : BlindedBeaconBlockBody preset fork} {range : HasBuilderApi fork}
    {payload : ExecutionPayload preset fork} :
    body.unblind range payload =
        .error (.headerMismatch (body.executionPayloadHeader range).blockHash payload.blockHash) ↔
      ∃ header, payload.header = .ok header ∧ header ≠ body.executionPayloadHeader range := by
  unfold BlindedBeaconBlockBody.unblind
  constructor
  · intro failed
    split at failed
    · simp at failed
    · rename_i header computed
      split at failed
      · simp at failed
      · exact ⟨header, computed, by assumption⟩
  · rintro ⟨header, computed, differs⟩
    simp [computed, differs]

/-- From Bellatrix to Fulu, a blinded body never fails for want of the header of the payload.

Before Gloas the header of a payload always computes, so no other failure occurs. -/
theorem BlindedBeaconBlockBody.unblind_ne_header {body : BlindedBeaconBlockBody preset fork}
    {range : HasBuilderApi fork} {payload : ExecutionPayload preset fork} (fault : Err) :
    body.unblind range payload ≠ .error (.header fault) := by
  obtain ⟨header, computed⟩ := ExecutionPayload.header_total payload
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
  simp only [BlindedBeaconBlockBody.unblind, computed]
  split <;> simp

/-- From Bellatrix to Fulu, a block that unblinds blinds back to the blinded block it came from. -/
theorem BlindedBeaconBlock.unblind_blind {block : BlindedBeaconBlock preset fork}
    {range : HasBuilderApi fork} {payload : ExecutionPayload preset fork}
    {full : BeaconBlock preset fork} (made : block.unblind range payload = .ok full) :
    full.blind range = .ok block := by
  cases body : block.body.unblind range payload with
  | error e => simp [BlindedBeaconBlock.unblind, body, bind, Except.bind] at made
  | ok fullBody =>
    simp only [BlindedBeaconBlock.unblind, body, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at made
    subst made
    simp [BeaconBlock.blind, BlindedBeaconBlockBody.unblind_blind body, bind, Except.bind, pure,
      Except.pure]

/-- From Bellatrix to Fulu, a signed blinded block that unblinds keeps its proposer and signature.

The block it gives blinds back to the blinded block. -/
theorem SignedBlindedBeaconBlock.unblind_blind {signed : SignedBlindedBeaconBlock preset fork}
    {range : HasBuilderApi fork} {payload : ExecutionPayload preset fork}
    {full : SignedBeaconBlock preset fork} (made : signed.unblind range payload = .ok full) :
    full.message.blind range = .ok signed.message ∧
      full.signature range.lt_izar = signed.signature ∧
      full.message.proposerIndex = signed.message.proposerIndex := by
  cases block : signed.message.unblind range payload with
  | error e => simp [SignedBlindedBeaconBlock.unblind, block, bind, Except.bind] at made
  | ok fullBlock =>
    simp only [SignedBlindedBeaconBlock.unblind, block, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at made
    subst made
    refine ⟨BlindedBeaconBlock.unblind_blind block, rfl, ?_⟩
    cases body : signed.message.body.unblind range payload with
    | error e => simp [BlindedBeaconBlock.unblind, body, bind, Except.bind] at block
    | ok fullBody =>
      simp only [BlindedBeaconBlock.unblind, body, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at block
      subst block
      rfl

/-- A blinded block whose body is sized is sized, since its other fields are fixed. -/
theorem BlindedBeaconBlock.sized_of_body {block : BlindedBeaconBlock preset fork}
    (sized : SszType.Sized block.body) : SszType.Sized block := by
  refine .container fun pair member => ?_
  simp [SszType.desc, SszType.toValue, SszFields.descs, SszFields.toValues] at member
  repeat' rcases member with rfl | member
  all_goals first | exact .byteVector _ _ | exact .uint _ _ | exact sized

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]

/-- From Bellatrix to Fulu, a blinded body has the root of its body.

The header of the payload has the root of the payload, and every other field is the same. -/
theorem BeaconBlockBody.hashTreeRoot_blind {body : BeaconBlockBody preset fork}
    {range : HasBuilderApi fork} {blinded : BlindedBeaconBlockBody preset fork}
    (made : body.blind range = .ok blinded) :
    SszType.hashTreeRoot blinded = SszType.hashTreeRoot body := by
  unfold SszType.hashTreeRoot
  rw [BeaconBlockBody.root_blind made]

/-- From Bellatrix to Fulu, a blinded block has the root of its block.

So the proposer signs the same root as for the full block. -/
theorem BeaconBlock.hashTreeRoot_blind {block : BeaconBlock preset fork}
    {range : HasBuilderApi fork} {blinded : BlindedBeaconBlock preset fork}
    (made : block.blind range = .ok blinded) :
    SszType.hashTreeRoot blinded = SszType.hashTreeRoot block := by
  cases made' : block.body.blind range with
  | error e => simp [BeaconBlock.blind, made', bind, Except.bind] at made
  | ok body =>
    simp [BeaconBlock.blind, made', bind, Except.bind, pure, Except.pure] at made
    subst made
    unfold SszType.hashTreeRoot
    congr 1
    change (do summaryRoot _ (← SszFields.roots _)) = (do summaryRoot _ (← SszFields.roots _))
    simp only [SszFields.roots, BeaconBlockBody.root_blind made']

/-- From Bellatrix to Fulu, a blinded block has the signing root of its block, under any domain.

So a signature over the blinded block is a signature over the full block. -/
theorem BeaconBlock.computeSigningRoot_blind {block : BeaconBlock preset fork}
    {range : HasBuilderApi fork} {blinded : BlindedBeaconBlock preset fork}
    (made : block.blind range = .ok blinded) (domain : Domain) :
    computeSigningRoot blinded domain = computeSigningRoot block domain := by
  simp [computeSigningRoot, BeaconBlock.hashTreeRoot_blind made]

/-- From Bellatrix to Fulu, a check of the blinded signature gives its result on the full block.

The block must name the proposer of the state.

The blinded check reads every value that the full check reads, so no other check can fail. -/
theorem verifyBlockSignature_unblind_of_ok {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {signed : SignedBlindedBeaconBlock preset fork}
    {range : HasBuilderApi fork} {payload : ExecutionPayload preset fork}
    {full : SignedBeaconBlock preset fork} (made : signed.unblind range payload = .ok full)
    (proposer : getBeaconProposerIndex state = .ok signed.message.proposerIndex) {valid : Bool}
    (checked : verifyBlindedBlockSignature config checks state signed = .ok valid) :
    verifyBlockSignature config checks state full = .ok valid := by
  obtain ⟨blinds, signature, index⟩ := SignedBlindedBeaconBlock.unblind_blind made
  have early : ¬ Fork.izar ≤ fork := Nat.not_le.mpr range.lt_izar
  -- The blinded check read the proposer's record, the domain and the signing root.
  simp only [verifyBlindedBlockSignature, proposer, liftAccessor, liftSsz, bind, Except.bind,
    Except.mapError] at checked
  cases record : getValidator state signed.message.proposerIndex with
  | error e => simp [record] at checked
  | ok validator =>
    cases domainOk : getDomain config state DOMAIN_BEACON_PROPOSER with
    | error e => simp [record, domainOk] at checked
    | ok domain =>
      cases rootOk : computeSigningRoot signed.message domain with
      | error e => simp [record, domainOk, rootOk] at checked
      | ok root =>
        simp only [record, domainOk, rootOk, pure, Except.pure, Except.ok.injEq] at checked
        -- The full block has the signing root, the proposer and the signature of the blinded one.
        rw [BeaconBlock.computeSigningRoot_blind blinds] at rootOk
        simp [verifyBlockSignature, liftAccessor, liftSsz, early, domainOk, rootOk, index, record,
          signature, checked, bind, Except.bind, Except.mapError, pure, Except.pure]

-- Both named presets meet the two assumptions below, by instance search.
example : NeZero Preset.mainnet.SYNC_COMMITTEE_SIZE.toNat := inferInstance

example : NeZero Preset.mainnet.MAX_COMMITTEES_PER_SLOT.toNat := inferInstance

example : NeZero Preset.minimal.SYNC_COMMITTEE_SIZE.toNat := inferInstance

example : NeZero Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat := inferInstance

variable [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]

/-- Before Gloas, a blinded body is sized, since the preset bounds every count in it. -/
theorem BlindedBeaconBlockBody.sized_of_lt (before : fork < .glamsterdam)
    (body : BlindedBeaconBlockBody preset fork) : SszType.Sized body := by
  apply SszType.sized_of_countsBounded
  have bound : ∀ x : UInt64, x.toNat < 2 ^ 256 :=
    fun x => Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (by decide)
  have gloas : ¬Fork.glamsterdam ≤ fork := not_switch_of_lt before
  have heze : ¬Fork.hegota ≤ fork := fun later => gloas (Nat.le_trans (by decide) later)
  have beforeHeze : fork < .hegota := Nat.lt_of_not_le heze
  have beforePq : fork < .izar := Nat.lt_trans before (by decide)
  have noPq : ¬Fork.izar ≤ fork := Nat.not_le_of_lt beforePq
  have product : ∀ x y : UInt64, x.toNat * y.toNat < 2 ^ 256 := fun x y =>
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (UInt64.toNat_lt x) (UInt64.toNat_lt y))
      (by decide)
  have forkList : ∀ {α : Type} [SszType α] {n : Nat} {p : Option Nat},
      (SszType.desc (ForkList .glamsterdam fork α n p)).countsBounded
        = (decide (n < 2 ^ 256) && (SszType.desc α).countsBounded) := by
    intro α _ n p
    rw [desc_forkList before]
    rfl
  have forkBitlist : ∀ {n : Nat} {p : Option Nat},
      (SszType.desc (ForkBitlist .glamsterdam fork n p)).countsBounded =
        decide (n < 2 ^ 256) := by
    intro n p
    simp only [SszType.desc, gloas, ite_false]
    rfl
  have attesters : maxAttesters preset fork < 2 ^ 256 := by
    unfold maxAttesters
    split
    · exact product _ _
    · exact bound _
  -- Before Izar the signature is a field, the fixed BLS signature, not a list with a preset limit.
  have signed : AttestationSigned fork := .inl beforePq
  have notSetPq : ¬Fork.pq ≤ fork := fun pq => noPq (Nat.le_trans (by decide) pq)
  have signature :
      (SszType.desc (AttestationSignatureValue preset fork)).countsBounded = true := by
    have chosen : ∀ (d : Decidable (Fork.pq ≤ fork)),
        Desc.countsBounded (@SszType.desc _
          (@instSszTypeIte _ d (XMSSSignatures preset) Cryptography.Bls.BLSSignature _ _)) =
            true := by
      intro d
      cases d
      · change (SszType.desc Cryptography.Bls.BLSSignature).countsBounded = true
        decide
      · exact (notSetPq ‹Fork.pq ≤ fork›).elim
    exact chosen _
  have attestation : (SszType.desc (Attestation preset fork)).countsBounded = true := by
    unfold SszType.desc Attestation.instSszType SszType.forkContainer
    by_cases electra : Fork.pectra ≤ fork <;>
      simp [gloas, electra, signed, SszType.container, SszFields.descs, Desc.countsBounded,
        Desc.allCountsBounded, forkBitlist, attesters, signature] <;> decide
  have indexed : (SszType.desc (IndexedAttestation preset fork)).countsBounded = true := by
    unfold SszType.desc instSszTypeIndexedAttestation SszType.forkContainer
    simp [gloas, signed, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, forkList, attesters, signature]
    decide
  have requests : (SszType.desc (ExecutionRequests preset fork)).countsBounded = true := by
    unfold SszType.desc ExecutionRequests.instSszType SszType.forkContainer
    simp [gloas, heze, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, forkList, bound]
    decide
  unfold SszType.desc BlindedBeaconBlockBody.instSszType
  by_cases altair : Fork.altair ≤ fork <;> by_cases bellatrix : Fork.bellatrix ≤ fork <;>
    by_cases capella : Fork.shapella ≤ fork <;> by_cases deneb : Fork.dencun ≤ fork <;>
    by_cases electra : Fork.pectra ≤ fork <;>
    simp [SszType.desc, SszType.container, SszFields.descs, Desc.countsBounded,
      Desc.allCountsBounded, altair, bellatrix, capella, deneb, electra, gloas, before, beforeHeze,
      beforePq, noPq, bound, attestation, indexed, requests, Desc.uint64, Desc.uint256]

/-- From Bellatrix to Fulu, a signature verifies on a blinded block exactly as on its full block. -/
theorem verifyBlindedBlockSignature_blind {config : Config} {checks : SignatureChecks}
    -- The state and the full block.
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The fork is in the builder API range, Bellatrix to Fulu, with a blinded block.
    {range : HasBuilderApi fork} {blinded : BlindedBeaconBlock preset fork}
    -- The blinded block is the full block with the header of its payload.
    (made : block.blind range = .ok blinded)
    -- The full block names the proposer of the state, which the blinded check reads.
    (proposer : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- The signature is arbitrary.
    (signature : Cryptography.Bls.BLSSignature) :
    -- Both checks read the same key, the same domain and the same signing root, so they agree.
    verifyBlindedBlockSignature config checks state { message := blinded, signature } =
      verifyBlockSignature config checks state
        { message := block, signature := fun _ => signature
          xmssSignature := fun later => absurd later (Nat.not_le.mpr range.lt_izar) } := by
  have early : ¬ Fork.izar ≤ fork := Nat.not_le.mpr range.lt_izar
  -- The domain and the signing root exist, so both checks fail only on the proposer's record.
  obtain ⟨domain, domainOk⟩ := getDomain_total config state DOMAIN_BEACON_PROPOSER none
  -- The blinded block is sized before Gloas, and has the signing root of the full block.
  obtain ⟨root, rootOk⟩ := computeSigningRoot_total blinded
    (BlindedBeaconBlock.sized_of_body (BlindedBeaconBlockBody.sized_of_lt range.2 blinded.body))
    domain
  rw [BeaconBlock.computeSigningRoot_blind made] at rootOk
  simp [verifyBlindedBlockSignature, verifyBlockSignature, proposer, liftAccessor, early,
    BeaconBlock.computeSigningRoot_blind made, domainOk, rootOk, liftSsz, bind, Except.bind,
    Except.mapError]

/-- From Bellatrix to Fulu, the proposer's signature checks the same on the unblinded block.

The check on the unblinded block is the check on the blinded block.

The block must name the proposer of the state. -/
theorem verifyBlockSignature_unblind {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {signed : SignedBlindedBeaconBlock preset fork}
    {range : HasBuilderApi fork} {payload : ExecutionPayload preset fork}
    {full : SignedBeaconBlock preset fork} (made : signed.unblind range payload = .ok full)
    (proposer : getBeaconProposerIndex state = .ok signed.message.proposerIndex) :
    verifyBlockSignature config checks state full =
      verifyBlindedBlockSignature config checks state signed := by
  obtain ⟨blinds, signature, index⟩ := SignedBlindedBeaconBlock.unblind_blind made
  have same := verifyBlindedBlockSignature_blind (config := config) (checks := checks) blinds
    (index ▸ proposer) (full.signature range.lt_izar)
  -- Before Izar the full block is its message and its BLS signature.
  have eta : full = ⟨full.message, fun _ => full.signature range.lt_izar,
      fun later => absurd later (Nat.not_le.mpr range.lt_izar)⟩ := by
    obtain ⟨message, bls, xmss⟩ := full
    congr
    funext later
    exact absurd later (Nat.not_le.mpr range.lt_izar)
  rw [eta, ← same]
  cases signed
  simp only at signature
  rw [signature]

end EthLib.Consensus
