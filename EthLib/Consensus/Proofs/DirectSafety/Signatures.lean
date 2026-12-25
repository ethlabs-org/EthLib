module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.ForkVersions
public import EthLib.Consensus.Proofs.Transition.RegisteredDeposits
public import EthLib.Consensus.Proofs.SignatureChecks
public import EthLib.Consensus.Proofs.Transition.SyncAggregateKeys
import EthLib.Consensus.Proofs.Containers.Misc
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Signatures of the accountable keys of direct safety

Two runs share a run from genesis to a state `x`, then split into two tails.

Each accountable key signed the signing roots of two conflicting objects.

This assumes sound BLS and XMSS checks on the calls that blocks of the runs made.

They say that none of those checks accepted a forgery.

Under the same assumptions, a key that one run newly slashes signed two conflicting objects.

Otherwise SHA-256 collides in the signing roots of that run.

This module does not show that a block of either run could include a slashing of those keys.

With a signature by the key alone on each data, a separate module shows when a state accepts one.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Each item of a list whose checks all pass has a check that passes. -/
private theorem allM_ok_true_of_mem {ε α : Type} {check : α → Except ε Bool} :
    ∀ {items : List α}, items.allM check = .ok true → ∀ item ∈ items, check item = .ok true
  | [], _, _, member => absurd member List.not_mem_nil
  | first :: rest, passed, item, member => by
    rw [List.allM_cons] at passed
    cases checked : check first with
    | error e => simp [checked, bind, Except.bind] at passed
    | ok result =>
      cases result
      · simp [checked, bind, Except.bind, pure, Except.pure] at passed
      · rw [checked] at passed
        rcases List.mem_cons.mp member with rfl | later
        · exact checked
        · exact allM_ok_true_of_mem passed item later

/-- At PQ each position of an accepted vote has an XMSS check under its resolved key. -/
theorem AttestationCheck.xmssVerified {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : AttestationCheck run key) (pq : .pq ≤ c.fork)
    (i : Fin c.indexed.attestingIndices.data.toList.length) :
    ∃ domain, ∃ root, ∃ signature : XMSSSignature,
      getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
        .ok domain ∧ computeSigningRoot c.indexed.data domain = .ok root ∧
      (c.indexed.signature.xmss pq).data[i.val]? = some signature ∧
      checks.xmssVerify (getValidatorXmssPubkey c.checked (Nat.le_trans (by decide) pq)
        c.indexed.attestingIndices.data.toList[i]) (pqSigningMessage root) signature = true := by
  have valid := c.valid
  simp only [isValidIndexedAttestation, pq, ↓reduceDIte] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  · split at valid
    · simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok, pure, Except.pure] at valid
      obtain ⟨domain, dom, root, signing, all⟩ := valid
      have passed := allM_ok_true_of_mem all i (List.mem_finRange _)
      have inside : i.val < (c.indexed.signature.xmss pq).data.size := by
        have := i.isLt
        omega
      cases read : getValidator c.checked c.indexed.attestingIndices.data.toList[i] with
      | error e =>
        rw [read] at passed
        simp [liftAccessor, Except.mapError, bind, Except.bind] at passed
      | ok validator =>
        have found := getValidator_eq_ok_iff.mp read
        rw [read] at passed
        refine ⟨domain, root, (c.indexed.signature.xmss pq).data[i.val]'inside, dom, signing,
          Array.getElem?_eq_getElem inside, ?_⟩
        simp [liftAccessor, Except.mapError, bind, Except.bind] at passed
        have same : getValidatorXmssPubkey c.checked (Nat.le_trans (by decide) pq)
            c.indexed.attestingIndices.data.toList[i] = validator.xmssPubkey := by
          simp only [getValidatorXmssPubkey, found]
        rw [same]
        simpa using passed
    · simp [pure, Except.pure] at valid

/-- A run keeps the genesis validators root of its first state. -/
theorem _root_.EthLib.Consensus.Run.genesisValidatorsRoot {g a : ForkedBeaconState preset}
    (run : Run config checks g a) :
    a.state.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
  genesisValidatorsRoot_chainSteps run.chainSteps

/-- A run from a genesis of deposits reaches only states that hold versions of the config. -/
theorem _root_.EthLib.Consensus.Run.forkVersions_ofConfig {g a : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g a) :
    a.state.forkVersions.OfConfig config := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  exact forkVersions_ofConfig_of_genesis_chainSteps initialized run.chainSteps

/-- A run from a genesis of deposits reaches only states that read one of two versions.

At each epoch the state reads the version of its fork, or that of the consensus fork before it. -/
theorem _root_.EthLib.Consensus.Run.versionAt_of_genesis {g a : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g a) (epoch : Epoch) :
    a.state.forkVersions.versionAt epoch = config.forkVersion a.fork ∨
      ∃ previous first, config.nextConsensusFork previous = some (a.fork, first) ∧
        a.state.forkVersions.versionAt epoch = config.forkVersion previous := by
  obtain ⟨hash, time, deposits, _, initialized⟩ := genesis
  exact versionAt_of_genesis_chainSteps initialized run.chainSteps epoch

/-- The state before a block of the run has the genesis validators root of the run. -/
theorem CheckSite.genesisValidatorsRoot {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (site : CheckSite run) :
    site.before.genesisValidatorsRoot = g.state.genesisValidatorsRoot := by
  obtain ⟨pre, -, -⟩ := run.contains_split _ site.member
  exact pre.genesisValidatorsRoot

/-- The steps before the operations of a block of the run reach the state at which they start. -/
theorem CheckSite.stateBeforeOperations_eq {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (site : CheckSite run) :
    stateBeforeOperations config checks site.engine site.before site.signed.message =
      .ok site.input := by
  obtain ⟨inputRun, inputEq⟩ := site.started.exists_run
  rw [inputEq]
  exact stateBeforeOperations_eq_result inputRun

/-- The call of an aggregate check of given keys on a state, when its domain and root compute.

It holds the keys, the signing root of the data as bytes, and the signature. -/
def keyedCall {α : Type} [SszType α] {fork : Fork} (config : Config)
    (state : BeaconState preset fork) (keys : Array BLSPubkey) (domainType : DomainType)
    (epoch : Epoch) (data : α) (signature : BLSSignature) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) := do
  let domain ← (getDomain config state domainType (some epoch)).toOption
  let root ← (computeSigningRoot data domain).toOption
  return (keys, bytesOfVector root, signature)

/-- The call of given keys is some call exactly when its domain and root give that call. -/
theorem keyedCall_eq_some_iff {α : Type} [SszType α] {fork : Fork}
    -- The state, the keys, the domain type, the epoch, the data, the signature and the call.
    {state : BeaconState preset fork} {keys : Array BLSPubkey} {domainType : DomainType}
    {epoch : Epoch} {data : α} {signature : BLSSignature}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call of the keys is `call` exactly when some domain and some root give the facts below.
    keyedCall config state keys domainType epoch data signature = some call ↔ ∃ domain root,
      -- The state gives that domain for the domain type at the epoch.
      getDomain config state domainType (some epoch) = .ok domain ∧
        -- The data has that signing root in that domain.
        computeSigningRoot data domain = .ok root ∧
        -- The call `call` holds the keys, that root as bytes, and the signature.
        call = (keys, bytesOfVector root, signature) := by
  simp only [keyedCall, Option.bind_eq_some_iff, bind, pure, Option.some.injEq,
    toOption_eq_some_iff, eq_comm (b := call), exists_and_left]

/-- The call of an aggregate check of signers on a state, when each of its reads succeeds.

It holds the keys of the signers, the signing root of the data as bytes, and the signature. -/
def checkCall {α : Type} [SszType α] {fork : Fork} (config : Config)
    (state : BeaconState preset fork) (indices : List ValidatorIndex) (domainType : DomainType)
    (epoch : Epoch) (data : α) (signature : BLSSignature) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) := do
  let keys ← (indices.toArray.mapM fun index => do
    return (← liftAccessor (getValidator state index)).pubkey).toOption
  keyedCall config state keys domainType epoch data signature

/-- The call of a check is some call exactly when each of its reads succeeds with that call. -/
theorem checkCall_eq_some_iff {α : Type} [SszType α] {fork : Fork}
    -- The state, the signers, the domain type, the epoch, the data, the signature and the call.
    {state : BeaconState preset fork} {indices : List ValidatorIndex} {domainType : DomainType}
    {epoch : Epoch} {data : α} {signature : BLSSignature}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call of the check is `call` exactly when some domain and some root give the facts below.
    checkCall config state indices domainType epoch data signature = some call ↔ ∃ domain root,
      -- Each signer is a validator of the state, and their keys in order are the keys of `call`.
      (indices.toArray.mapM fun index => do
          return (← liftAccessor (getValidator state index)).pubkey) = .ok call.1 ∧
        -- The state gives that domain for the domain type at the epoch.
        getDomain config state domainType (some epoch) = .ok domain ∧
        -- The data has that signing root in that domain.
        computeSigningRoot data domain = .ok root ∧
        -- The rest of `call` is that root as bytes and the signature.
        call.2 = (bytesOfVector root, signature) := by
  obtain ⟨keys, bytes, signature⟩ := call
  simp only [checkCall, Option.bind_eq_some_iff, bind, toOption_eq_some_iff,
    keyedCall_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, keysOk, domain, root, domainOk, rootOk, rfl, rfl, rfl⟩
    exact ⟨domain, root, keysOk, domainOk, rootOk, rfl, rfl⟩
  · rintro ⟨domain, root, keysOk, domainOk, rootOk, rfl, rfl⟩
    exact ⟨_, keysOk, domain, root, domainOk, rootOk, rfl, rfl, rfl⟩

/-- The call of a check holds one key for each signer. -/
theorem size_of_checkCall_eq_some {α : Type} [SszType α] {fork : Fork}
    {state : BeaconState preset fork} {indices : List ValidatorIndex} {domainType : DomainType}
    {epoch : Epoch} {data : α} {signature : BLSSignature}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    (called : checkCall config state indices domainType epoch data signature = some call) :
    call.1.size = indices.length := by
  obtain ⟨-, -, mapped, -, -, -⟩ := checkCall_eq_some_iff.mp called
  simpa using (array_mapM_ok mapped).1

/-- The call of a check of an indexed attestation on a state, when each of its reads succeeds.

It holds the keys that the check reads, the signing root as bytes, and the signature.

From Izar an attestation has no BLS signature, so there is no call. -/
def indexedCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (indexed : IndexedAttestation preset fork) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) :=
  if before : fork < .izar then
    checkCall config state indexed.attestingIndices.data.toList DOMAIN_BEACON_ATTESTER
      indexed.data.target.epoch indexed.data (indexed.signature.bls before)
  else none

/-- The call of a check is some call exactly when each of its reads succeeds with that call. -/
theorem indexedCall_eq_some_iff {fork : Fork}
    -- The state, the indexed attestation and the call.
    {state : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork} {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call is `call` exactly before Izar, when some domain and root give the facts below.
    indexedCall config state indexed = some call ↔ ∃ before : fork < .izar, ∃ domain root,
      -- Each attester is a validator of the state, and their keys in order are those of `call`.
      (indexed.attestingIndices.data.toList.toArray.mapM fun index => do
          return (← liftAccessor (getValidator state index)).pubkey) = .ok call.1 ∧
        -- The state gives that attester domain at the target epoch of the data.
        getDomain config state DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
          .ok domain ∧
        -- The data has that signing root in that domain.
        computeSigningRoot indexed.data domain = .ok root ∧
        -- The rest of `call` is that root as bytes and the BLS signature of the attestation.
        call.2 = (bytesOfVector root, indexed.signature.bls before) := by
  unfold indexedCall
  by_cases before : fork < .izar
  · rw [dite_eq_left before, checkCall_eq_some_iff]
    exact ⟨fun called => ⟨before, called⟩, fun ⟨_, called⟩ => called⟩
  · rw [dite_eq_right before]
    exact ⟨fun called => by simp at called, fun ⟨early, _⟩ => absurd early before⟩

/-- The call of a check of an indexed payload attestation, when each of its reads succeeds.

It holds the keys that the check reads, the signing root as bytes, and the signature. -/
def indexedPayloadCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (indexed : IndexedPayloadAttestation preset) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) :=
  checkCall config state indexed.attestingIndices.data.toList DOMAIN_PTC_ATTESTER
    (computeEpochAtSlot preset indexed.data.slot) indexed.data indexed.signature

/-- The call of a payload attestation check is some call exactly when its reads give that call. -/
theorem indexedPayloadCall_eq_some_iff {fork : Fork}
    -- The state, the indexed payload attestation and the call.
    {state : BeaconState preset fork}
    {indexed : IndexedPayloadAttestation preset}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call of the check is `call` exactly when some domain and some root give the facts below.
    indexedPayloadCall config state indexed = some call ↔ ∃ domain root,
      -- Each attester is a validator of the state, and their keys in order are those of `call`.
      (indexed.attestingIndices.data.toList.toArray.mapM fun index => do
          return (← liftAccessor (getValidator state index)).pubkey) = .ok call.1 ∧
        -- The state gives that payload timeliness domain at the epoch of the slot of the data.
        getDomain config state DOMAIN_PTC_ATTESTER
            (some (computeEpochAtSlot preset indexed.data.slot)) = .ok domain ∧
        -- The data has that signing root in that domain.
        computeSigningRoot indexed.data domain = .ok root ∧
        -- The rest of `call` is that root as bytes and the signature of the attestation.
        call.2 = (bytesOfVector root, indexed.signature) :=
  checkCall_eq_some_iff

/-- The call that checks a signed header under `key`, when its domain and signing root compute.

It holds the key, the signing root as bytes, and the signature.

From Izar a header has no BLS signature, so there is no call. -/
def headerCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (key : BLSPubkey) (header : SignedBeaconBlockHeader fork) :
    Option (BLSPubkey × ByteArray × BLSSignature) :=
  if before : fork < .izar then do
    let domain ← (getDomain config state DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot preset header.message.slot))).toOption
    let root ← (computeSigningRoot header.message domain).toOption
    return (key, bytesOfVector root, header.signature before)
  else none

/-- Before Izar, a header check has some call exactly when its domain and signing root give it.

From Izar it has none. -/
theorem headerCall_eq_some_iff {fork : Fork} {state : BeaconState preset fork} {key : BLSPubkey}
    {header : SignedBeaconBlockHeader fork} {call : BLSPubkey × ByteArray × BLSSignature} :
    headerCall config state key header = some call ↔ ∃ before : fork < .izar, ∃ domain root,
      getDomain config state DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset header.message.slot)) = .ok domain ∧
        computeSigningRoot header.message domain = .ok root ∧
        call = (key, bytesOfVector root, header.signature before) := by
  unfold headerCall
  by_cases before : fork < .izar
  · rw [dite_eq_left before]
    simp only [Option.bind_eq_some_iff, bind, pure, Option.some.injEq, toOption_eq_some_iff]
    constructor
    · rintro ⟨domain, domainOk, root, rootOk, rfl⟩
      exact ⟨before, domain, root, domainOk, rootOk, rfl⟩
    · rintro ⟨_, domain, root, domainOk, rootOk, rfl⟩
      exact ⟨domain, domainOk, root, rootOk, rfl⟩
  · rw [dite_eq_right before]
    exact ⟨fun called => by simp at called, fun ⟨early, _⟩ => absurd early before⟩

/-- The aggregate calls of the accepted checks of indexed attestations that blocks of the run made.

Each call holds the keys that the check read, its signing root as bytes, and the signature.

Only the checks before Izar have such a call. -/
def aggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : AttestationCheck run key, indexedCall config c.checked c.indexed = some call}

/-- Each accepted check of an indexed attestation of the run verifies a signature.

Before Izar it verifies a BLS aggregate, and from PQ an XMSS signature for each position.

From Izar to PQ the check verifies none, so this says the run accepted no vote in that span. -/
def VoteChecksSigned {g a : ForkedBeaconState preset} (run : Run config checks g a) : Prop :=
  ∀ key (c : AttestationCheck run key), c.fork < .izar ∨ .pq ≤ c.fork

/-- A run that ends before Izar accepted no vote from Izar to PQ. -/
theorem VoteChecksSigned.of_lt_izar {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (early : a.fork < .izar) : VoteChecksSigned run := fun _ c => by
  obtain ⟨_, tail, _⟩ := run.contains_split _ c.member
  exact .inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early)

/-- A run from genesis accepted no vote from Izar to PQ.

No state of the run is at Izar (`Run.fork_ne_izar`). -/
theorem VoteChecksSigned.of_genesis {g a : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g a) : VoteChecksSigned run :=
  fun _ c => by
  obtain ⟨pre, -, -⟩ := run.contains_split _ c.member
  by_cases early : c.fork < .izar
  · exact .inl early
  · exact .inr (pre.pq_le_of_izar_le genesis (Nat.le_of_not_lt early))

/-- A tail appended to a prefix that accepted no vote from Izar to PQ accepts none either.

That holds when the tail ends before Izar, or starts at PQ or later.

A check of the tail runs at a fork between the tail's two ends. -/
theorem VoteChecksSigned.append {g x a : ForkedBeaconState preset}
    {shared : Run config checks g x} (tail : Run config checks x a)
    (votes : VoteChecksSigned shared) (sides : a.fork < .izar ∨ .pq ≤ x.fork) :
    VoteChecksSigned (shared.append tail) := fun key c => by
  rcases (Run.contains_append shared tail _).mp c.member with member | member
  · exact votes key { c with member }
  · obtain ⟨pre, post, -⟩ := tail.contains_split _ member
    rcases sides with early | late
    · exact .inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early)
    · exact .inr (Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps))

/-- A PQ verification and the registry identity, if any, at its signer index. -/
structure XmssVoteCall where
  identity : Option BLSPubkey
  key : XMSSPubkey
  root : Root
  signature : XMSSSignature

/-- Calls at every position of the accepted PQ checks, including a lookup that returns zero. -/
def xmssVoteCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set XmssVoteCall :=
  {call | ∃ c : CheckSite run, ∃ checked indexed, ∃ pq : .pq ≤ c.fork,
    AttestationSite config checks c.input c.signed.message.body c.before.latestBlockHeader.slot
      checked indexed ∧ isValidIndexedAttestation config checks checked indexed = .ok true ∧
    ∃ i : Fin indexed.attestingIndices.data.toList.length, ∃ domain,
      let idx := indexed.attestingIndices.data.toList[i]
      call.identity = (checked.validators.data[idx.toNat]?).map Validator.pubkey ∧
      call.key = getValidatorXmssPubkey checked (Nat.le_trans (by decide) pq) idx ∧
      getDomain config checked DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
        .ok domain ∧ computeSigningRoot indexed.data domain = .ok call.root ∧
      (indexed.signature.xmss pq).data[i.val]? = some call.signature}

/-- Every successful call authenticates its registry identity on the root it checked. -/
def XmssVoteSoundOn (checks : SignatureChecks) (calls : Set XmssVoteCall)
    (signed : BLSPubkey → ByteArray → Prop) : Prop :=
  ∀ c ∈ calls, checks.xmssVerify c.key (pqSigningMessage c.root) c.signature = true →
    ∃ identity, c.identity = some identity ∧ signed identity (bytesOfVector c.root)

/-- A run that ends before PQ made no PQ vote calls. -/
theorem xmssVoteCalls_before {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (early : a.fork < .pq) : xmssVoteCalls run = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro call ⟨c, _, _, pq, _⟩
  obtain ⟨_, tail, _⟩ := run.contains_split _ c.member
  exact Nat.not_le_of_lt early (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps))

/-- When both runs end before PQ, the BLS assumptions suffice. -/
theorem xmssVoteSoundOn_before {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (ha : a.fork < .pq) (hb : b.fork < .pq)
    (signed : BLSPubkey → ByteArray → Prop) :
    XmssVoteSoundOn checks (xmssVoteCalls left ∪ xmssVoteCalls right) signed := by
  simp [XmssVoteSoundOn, xmssVoteCalls_before left ha, xmssVoteCalls_before right hb]

/-- The BLS calls of the accepted checks of slashed headers that blocks of the run made.

Each call holds the key of the proposer, the signing root of a header as bytes, and its signature.

Each proposer slashing before Izar gives two calls, one for each of its headers. -/
def verifyCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2],
      headerCall config c.checked key header = some call}

/-- From Gloas, a check of a payload attestation that a block of the run executed and accepted.

From Izar a block carries no payload attestation, so there is no such check.

The check ran where the operations of the block put it, in the fold of the payload attestations.

That fold starts from the state after the changes of credentials, and each check keeps the state. -/
structure PayloadAttestationCheck {g a : ForkedBeaconState preset} (run : Run config checks g a)
    extends CheckSite run where
  gloas : .glamsterdam ≤ fork
  /-- The operations of the block, from the state at which they start. -/
  operations : OperationsGloasRun config checks input signed.message.body gloas
    before.latestBlockHeader.slot
  attestation : PayloadAttestation preset
  /-- The state that the check reads. -/
  checked : BeaconState preset fork
  /-- The fold of the payload attestations reaches that state just before the attestation. -/
  visits : FoldVisits (processPayloadAttestation config checks · gloas ·) operations.changed
    signed.message.body.payloadVotes.toList checked attestation
  indexed : IndexedPayloadAttestation preset
  indexedOk : getIndexedPayloadAttestation config checked gloas attestation = .ok indexed
  valid : isValidIndexedPayloadAttestation config checks checked indexed = .ok true

/-- From Gloas, the calls of the accepted payload attestation checks that blocks of the run made.

Each call holds the keys that the check read, its signing root as bytes, and the signature. -/
def payloadAttestationCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ c : PayloadAttestationCheck run,
    indexedPayloadCall config c.checked c.indexed = some call}

/-- The sync committees and the sync aggregates of the accepted sync checks of the run.

Sync checks run from Altair through Heze.

Each check reads the current sync committee of the state after the operations of its block. -/
def syncAggregateChecks {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (SyncCommittee preset × SyncAggregate preset) :=
  {pair | ∃ c : CheckSite run, ∃ block : BlockRun config checks c.engine c.before c.signed.message,
    block.result = c.after ∧ ∃ during : .altair ≤ c.fork ∧ c.fork < .izar,
      pair = ((block.operated.currentSyncCommittee during).value,
        c.signed.message.body.syncAggregate during)}

/-- The call of the check of a sync aggregate on a state, when its reads succeed.

The fork is from Altair through Heze.

It holds the keys of the members whose bit is set, in committee order, one for each such seat.

It also holds the signing root of the block root at the slot before as bytes, and the signature.

The check itself may read other keys. -/
def syncAggregateCall {fork : Fork} (config : Config) (state : BeaconState preset fork)
    (during : .altair ≤ fork ∧ fork < .izar) (aggregate : SyncAggregate preset) :
    Option (Array BLSPubkey × ByteArray × BLSSignature) := do
  -- The root of the block at the slot before, `max(s, 1) - 1` for the slot `s` of the state.
  let root ← (getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1)).toOption
  keyedCall config state
    ((state.currentSyncCommittee during).value.participantKeys aggregate.syncCommitteeBits)
    DOMAIN_SYNC_COMMITTEE (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1)) root
    aggregate.syncCommitteeSignature

/-- The call of a sync aggregate check is some call exactly when its reads give that call. -/
theorem syncAggregateCall_eq_some_iff {fork : Fork}
    -- A state of that fork.
    {state : BeaconState preset fork}
    -- The fork of the state is from Altair through Heze.
    {during : .altair ≤ fork ∧ fork < .izar}
    -- A sync aggregate and a call.
    {aggregate : SyncAggregate preset}
    {call : Array BLSPubkey × ByteArray × BLSSignature} :
    -- The call is `call` exactly when some block root, domain and signing root give these facts.
    syncAggregateCall config state during aggregate = some call ↔ ∃ root domain signingRoot,
      -- The state gives that block root at the slot before its own, `max(s, 1) - 1`.
      getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root ∧
        -- The state gives that sync committee domain at the epoch of that slot.
        getDomain config state DOMAIN_SYNC_COMMITTEE
          (some (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1))) = .ok domain ∧
        -- The block root has that signing root in that domain.
        computeSigningRoot root domain = .ok signingRoot ∧
        -- The call holds the keys of the set seats, that signing root as bytes, and the signature.
        call = ((state.currentSyncCommittee during).value.participantKeys
            aggregate.syncCommitteeBits,
          bytesOfVector signingRoot, aggregate.syncCommitteeSignature) := by
  simp only [syncAggregateCall, Option.bind_eq_some_iff, bind, toOption_eq_some_iff,
    keyedCall_eq_some_iff]
  exact ⟨fun ⟨root, rootOk, domain, signingRoot, rest⟩ => ⟨root, domain, signingRoot, rootOk, rest⟩,
    fun ⟨root, domain, signingRoot, rootOk, rest⟩ => ⟨root, rootOk, domain, signingRoot, rest⟩⟩

/-- The calls of the accepted sync checks of the run, each under its signers' keys.

Sync checks run from Altair through Heze.

Each call holds the keys of the members whose bit is set, the signing root and the signature.

A sync committee may hold a key in several seats.

A call lists such a key once for each of its seats whose bit is set. -/
def syncAggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ c : CheckSite run, ∃ block : BlockRun config checks c.engine c.before c.signed.message,
    block.result = c.after ∧ ∃ during : .altair ≤ c.fork ∧ c.fork < .izar,
      syncAggregateCall config block.operated during
        (c.signed.message.body.syncAggregate during) = some call}

/-- The XMSS checks of both headers of each accepted proposer slashing, at the checked state.

Headers are signed with XMSS from Izar. -/
def xmssHeaderCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set XmssVoteCall :=
  {call | ∃ identity, ∃ c : HeaderCheck run identity, ∃ izar : .izar ≤ c.fork,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], ∃ domain root,
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset header.message.slot)) = .ok domain ∧
      computeSigningRoot header.message domain = .ok root ∧
      call = ⟨some identity, getValidatorXmssPubkey c.checked (Nat.le_trans (by decide) izar)
        header.message.proposerIndex, root, header.xmssSignature izar⟩}

/-- A run ending before Izar has no XMSS header checks. -/
theorem xmssHeaderCalls_before {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (early : a.fork < .izar) : xmssHeaderCalls run = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro call ⟨_, c, pq, _⟩
  obtain ⟨_, tail, _⟩ := run.contains_split _ c.member
  exact Nat.not_le_of_lt early (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps))

/-- `key` signed `root`, the signing root of `object` in a domain of the given type and version.

The domain is that of the given genesis validators root and of the given fork version. -/
def SignedIn (config : Config) (genesisRoot : Root) (signed : BLSPubkey → ByteArray → Prop)
    (key : BLSPubkey) (domainType : DomainType) (version : Version) {α : Type} [SszType α]
    (object : α) (root : Root) : Prop :=
  ∃ domain, computeDomain config domainType version genesisRoot = .ok domain ∧
    computeSigningRoot object domain = .ok root ∧ signed key (bytesOfVector root)

/-- The attestation data of the accepted checks of indexed attestations of the run.

Each comes with the attester domain that its check reads, at the target epoch of the data. -/
def attestationSignings {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (AttestationData × Domain) :=
  {pair | ∃ key, ∃ c : AttestationCheck run key, c.indexed.data = pair.1 ∧
    getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
      .ok pair.2}

/-- The headers of the accepted checks of proposer slashings of the run.

Each comes with the proposer domain that its check reads, at the epoch of the slot of the header. -/
def headerSignings {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (BeaconBlockHeader × Domain) :=
  {pair | ∃ key, ∃ c : HeaderCheck run key,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], header.message = pair.1 ∧
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset header.message.slot)) = .ok pair.2}

/-- Two different inputs of the SHA-256 node hash with one digest, in signing roots of two runs.

The two inputs are messages of the signing roots of one or two checked objects of the runs.

Both objects are attestation data, or both are headers, each in the domain of its check. -/
def SigningEvidence {g a b : ForkedBeaconState preset} (one : Run config checks g a)
    (two : Run config checks g b) : Prop :=
  (∃ p ∈ attestationSignings one ∪ attestationSignings two,
    ∃ q ∈ attestationSignings one ∪ attestationSignings two,
      ∃ x ∈ signingMessages p.1 p.2, ∃ y ∈ signingMessages q.1 q.2, MessageCollision x y) ∨
    ∃ p ∈ headerSignings one ∪ headerSignings two,
      ∃ q ∈ headerSignings one ∪ headerSignings two,
        ∃ x ∈ signingMessages p.1 p.2, ∃ y ∈ signingMessages q.1 q.2, MessageCollision x y

/-- `key` signed the signing roots of two conflicting objects, and the two roots differ.

The two roots differ, so the two signatures are two signatures, not one. -/
def SignedConflict (config : Config) (genesisRoot : Root) (reference : ForkedBeaconState preset)
    (signed : BLSPubkey → ByteArray → Prop) (key : BLSPubkey) : Prop :=
  -- They are two attestation data that the test of slashable votes flags.
  --
  -- Each is in an attester domain.
  --
  -- The two attestation data may take two forks.
  (∃ (d₁ d₂ : AttestationData) (f₁ f₂ : Fork) (r₁ r₂ : Root),
      isSlashableAttestationData d₁ d₂ = true ∧ r₁ ≠ r₂ ∧
      -- Each domain is that of the given genesis validators root.
      --
      -- It is also that of the version of a fork of the config.
      SignedIn config genesisRoot signed key DOMAIN_BEACON_ATTESTER (config.forkVersion f₁) d₁
        r₁ ∧
      SignedIn config genesisRoot signed key DOMAIN_BEACON_ATTESTER (config.forkVersion f₂) d₂
        r₂) ∨
    -- Or they are two different headers of one slot, each in a proposer domain, under one fork.
    ∃ (h₁ h₂ : BeaconBlockHeader) (f : Fork) (r₁ r₂ : Root), h₁.slot = h₂.slot ∧
      h₁.proposerIndex = h₂.proposerIndex ∧ h₁ ≠ h₂ ∧ r₁ ≠ r₂ ∧
      -- Their proposer index holds `key` in the registry of the reference state.
      (∃ v, reference.state.validators.data[h₁.proposerIndex.toNat]? = some v ∧
        v.pubkey = key) ∧
      SignedIn config genesisRoot signed key DOMAIN_BEACON_PROPOSER (config.forkVersion f) h₁ r₁ ∧
      SignedIn config genesisRoot signed key DOMAIN_BEACON_PROPOSER (config.forkVersion f) h₂ r₂

/-- An accepted check of an indexed attestation that names `key` is a signature by `key`. -/
private theorem AttestationCheck.blsSigned {g a : ForkedBeaconState preset}
    {run : Run config checks g a}
    {key : BLSPubkey} (c : AttestationCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    -- The check runs before Izar.
    (before : c.fork < .izar)
    -- No aggregate call of the run accepted a forgery under `signed`.
    (sound : checks.AggregateSoundOn (· ∈ aggregateCalls run) signed) :
    -- Some domain and root have the facts below.
    ∃ domain root,
      -- The domain is what the checked state reads at the target epoch of the data.
      getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
        .ok domain ∧
      -- The root is the signing root of the data in that domain, and the key signed it.
      computeSigningRoot c.indexed.data domain = .ok root ∧ signed key (bytesOfVector root) := by
  obtain ⟨pubkeys, domain, root, keysOk, domainOk, rootOk, verified⟩ :=
    isValidIndexedAttestation_signature c.valid before
  -- The call is one of the aggregate calls of the run.
  have call : (pubkeys, bytesOfVector root, c.indexed.signature.bls before) ∈
      aggregateCalls run :=
    ⟨key, c, indexedCall_eq_some_iff.mpr ⟨before, domain, root, keysOk, domainOk, rootOk, rfl⟩⟩
  obtain ⟨i, member, v, found, rfl⟩ := c.signer
  -- The aggregate reads the key of each of its indices, so it holds the key of `i`.
  have holds : v.pubkey ∈ pubkeys := by
    simp only [bind_pure_comp, Array.mapM_eq_mapM_toList] at keysOk
    cases mapped : (c.indexed.attestingIndices.data.toList.mapM fun index =>
        Validator.pubkey <$> liftAccessor (getValidator c.checked index)) with
    | error e =>
      rw [mapped] at keysOk
      cases keysOk
    | ok ys =>
      rw [mapped] at keysOk
      simp only [Functor.map, Except.map, Except.ok.injEq] at keysOk
      subst keysOk
      obtain ⟨y, mem, read⟩ := exists_mem_of_mapM_ok mapped member
      simp [getValidator, found, liftAccessor, Except.mapError, Functor.map, Except.map] at read
      subst read
      simpa using mem
  exact ⟨domain, root, domainOk, rootOk, sound _ _ _ call verified _ holds⟩

/-- An accepted check authenticates its signer's identity under the soundness of its scheme.

The check must verify a signature: before Izar, or from PQ. -/
theorem AttestationCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : AttestationCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    (verifies : c.fork < .izar ∨ .pq ≤ c.fork)
    (sound : checks.AggregateSoundOn (· ∈ aggregateCalls run) signed)
    (xmss : XmssVoteSoundOn checks (xmssVoteCalls run) signed) :
    ∃ domain root, (c.indexed.data, domain) ∈ attestationSignings run ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      SignedIn config g.state.genesisValidatorsRoot signed key DOMAIN_BEACON_ATTESTER
        (c.before.forkVersions.versionAt c.indexed.data.target.epoch) c.indexed.data root := by
  obtain ⟨domain, root, domainOk, rootOk, authenticated⟩ : ∃ domain root,
      getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
        .ok domain ∧ computeSigningRoot c.indexed.data domain = .ok root ∧
        signed key (bytesOfVector root) := by
    by_cases pq : .pq ≤ c.fork
    · obtain ⟨idx, member, v, found, keyEq⟩ := c.signer
      obtain ⟨n, inside, atIndex⟩ := List.getElem_of_mem member
      let i : Fin c.indexed.attestingIndices.data.toList.length := ⟨n, inside⟩
      obtain ⟨domain, root, sig, dom, hashing, bytes, verified⟩ := c.xmssVerified pq i
      let call : XmssVoteCall := ⟨some key, getValidatorXmssPubkey c.checked
        (Nat.le_trans (by decide) pq) c.indexed.attestingIndices.data.toList[i], root, sig⟩
      have identity : some key = (c.checked.validators.data[idx.toNat]?).map Validator.pubkey := by
        simp [found, keyEq]
      have site : call ∈ xmssVoteCalls run :=
        ⟨c.toCheckSite, c.checked, c.indexed, pq, c.site, c.valid, i, domain,
          by simpa [i, atIndex, call] using identity, rfl, dom, hashing, bytes⟩
      obtain ⟨id, same, signs⟩ := xmss call site verified
      exact ⟨domain, root, dom, hashing, (Option.some.inj same).symm ▸ signs⟩
    · exact c.blsSigned (verifies.resolve_right pq) sound
  have signing : (c.indexed.data, domain) ∈ attestationSignings run := ⟨key, c, rfl, domainOk⟩
  -- The checked state follows the state before the block, so it keeps its genesis root.
  have rooted : c.checked.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
    (c.site.frame.genesisValidatorsRoot.trans
      (frame_operationsInput c.started).genesisValidatorsRoot).trans
      c.toCheckSite.genesisValidatorsRoot
  -- The checked state keeps the fork versions of the state before the block.
  have versions : c.checked.forkVersions = c.before.forkVersions :=
    c.site.frame.forkVersions.trans (frame_operationsInput c.started).forkVersions
  -- The domain is that of the genesis root of the checked state and of one of its versions.
  simp only [getDomain, Option.getD_some, mapError_ok_iff, rooted, versions] at domainOk
  exact ⟨domain, root, signing, rootOk, domain, domainOk, rootOk, authenticated⟩

/-- Both headers of a checked proposer slashing are signatures by `key`. -/
theorem HeaderCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : HeaderCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    -- No header call of the run accepted a forgery under `signed`.
    (sound : checks.VerifySoundOn (· ∈ verifyCalls run) signed)
    (xmss : XmssVoteSoundOn checks (xmssHeaderCalls run) signed) :
    -- The facts below hold for each of the two headers of the slashing.
    ∀ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2],
      -- The header and the domain of its check are a signing of the run.
      ∃ domain root, (header.message, domain) ∈ headerSignings run ∧
        -- The signed root is the root of that signing.
        computeSigningRoot header.message domain = .ok root ∧
        -- The key signed the signing root of the header, in the proposer domain of the run.
        SignedIn config g.state.genesisValidatorsRoot signed key DOMAIN_BEACON_PROPOSER
          -- The version is what the state before the block reads at the epoch of the header's slot.
          (c.before.forkVersions.versionAt (computeEpochAtSlot preset header.message.slot))
          header.message root := by
  -- The checked state follows the state before the block, so it keeps its genesis root.
  have rooted : c.checked.genesisValidatorsRoot = g.state.genesisValidatorsRoot :=
    ((BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      c.earlier).genesisValidatorsRoot.trans
      (frame_operationsInput c.started).genesisValidatorsRoot).trans
      c.toCheckSite.genesisValidatorsRoot
  intro header member
  have checked : checkHeaderSignature config checks c.checked key header = .ok () := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact c.first
    · exact c.second
  obtain ⟨domain, root, domainOk, rootOk, verified⟩ := checkHeaderSignature_ok checked
  have authenticated : signed key (bytesOfVector root) := by
    by_cases izar : .izar ≤ c.fork
    · let call : XmssVoteCall := ⟨some key, getValidatorXmssPubkey c.checked
        (Nat.le_trans (by decide) izar) header.message.proposerIndex, root,
        header.xmssSignature izar⟩
      have site : call ∈ xmssHeaderCalls run :=
        ⟨key, c, izar, header, member, domain, root, domainOk, rootOk, rfl⟩
      obtain ⟨identity, same, signs⟩ := xmss call site (by simpa [call, izar] using verified)
      exact (Option.some.inj same).symm ▸ signs
    · -- The call is one of the BLS header calls of the run.
      have before := Nat.lt_of_not_ge izar
      have site : (key, bytesOfVector root, header.signature before) ∈ verifyCalls run :=
        ⟨key, c, header, member,
          headerCall_eq_some_iff.mpr ⟨before, domain, root, domainOk, rootOk, rfl⟩⟩
      exact sound _ _ _ site (by simpa [izar] using verified)
  -- The header and its domain are one of the header signings of the run.
  have signing : (header.message, domain) ∈ headerSignings run :=
    ⟨key, c, header, member, rfl, domainOk⟩
  -- The checked state keeps the fork versions of the state before the block.
  have versions : c.checked.forkVersions = c.before.forkVersions :=
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      c.earlier).forkVersions.trans (frame_operationsInput c.started).forkVersions
  -- The domain is that of the genesis root of the checked state and of one of its versions.
  simp only [getDomain, Option.getD_some, mapError_ok_iff, rooted, versions] at domainOk
  exact ⟨domain, root, signing, rootOk, domain, domainOk, rootOk, authenticated⟩

/-- The state before a block of a run from a genesis of deposits reads a version of the config.

At each epoch, that version is the version of a fork of the config. -/
theorem CheckSite.versionAt {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (site : CheckSite run) (genesis : Genesis config checks g) (epoch : Epoch) :
    ∃ read : Fork, site.before.forkVersions.versionAt epoch = config.forkVersion read := by
  obtain ⟨pre, -, -⟩ := run.contains_split _ site.member
  exact (pre.forkVersions_ofConfig genesis).versionAt epoch

/-- A block step of a tail, read as a block step of the run that the tail ends. -/
def CheckSite.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} (site : CheckSite tail) : CheckSite (shared.append tail) :=
  { site with member := (shared.contains_append tail _).mpr (.inr site.member) }

/-- A check of an indexed attestation by a tail, read as a check by the run that it ends. -/
def AttestationCheck.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} {key : BLSPubkey} (c : AttestationCheck tail key) :
    AttestationCheck (shared.append tail) key :=
  { c with toCheckSite := c.toCheckSite.lift shared }

/-- A check of a proposer slashing by a tail, read as a check by the run that it ends. -/
def HeaderCheck.lift {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    {tail : Run config checks x a} {key : BLSPubkey} (c : HeaderCheck tail key) :
    HeaderCheck (shared.append tail) key :=
  { c with toCheckSite := c.toCheckSite.lift shared }

/-- The proposer of a proposer slashing checked in a tail holds its key at its index at `x`.

The key is at some index of the registry at `x`, and the runs start at a genesis from deposits.

The registry keeps its keys and their distinctness, so the proposer index is that index. -/
theorem HeaderCheck.proposerIndex_eq {g x a : ForkedBeaconState preset}
    (shared : Run config checks g x) {tail : Run config checks x a} {key : BLSPubkey}
    (c : HeaderCheck tail key) (genesis : Genesis config checks g)
    (within : IzarUncrossed x.fork a.fork) (possessed : shared.RegistrationsPossessed)
    (keys : NoLegacyKeyCollision shared) {i : Nat}
    {v : Validator} (found : x.state.validators.data[i]? = some v) (keyEq : v.pubkey = key) :
    c.slashing.signedHeader1.message.proposerIndex.toNat = i := by
  obtain ⟨pre, post, -⟩ := tail.contains_split _ c.member
  have preWithin := ((Run.nil.snoc (.block c.engine c.signed c.due c.applied)).append
    post).izarUncrossed_prefix within
  -- The registry at `x` is a prefix of the registry before the block.
  have prefixed := (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps preWithin).1
  -- From Izar the keys before the block are distinct too, and no step up to the check adds one.
  --
  -- Before Izar the frame of these steps keeps the keys distinct.
  have frame : BlockFrame c.before c.checked :=
    (frame_operationsInput c.started).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) c.earlier)
  have start := (shared.append pre).pubkeysDistinct_of_keys genesis
    (possessed.applied.append (pre.appliedKeysPossessed_of_uncrossed preWithin))
    (keys.append pre preWithin)
  have distinct : PubkeysDistinct c.checked := by
    by_cases early : c.fork < .pq
    · exact frame.pubkeysDistinct early start
    have size : c.checked.validators.data.size = c.before.validators.data.size :=
      (foldlM_ok_rel (fun s t : BeaconState preset c.fork =>
          t.validators.data.size = s.validators.data.size) (fun _ => rfl)
        (fun one two => two.trans one)
        (fun _ _ _ ok => (sameSizes_processProposerSlashing ok).1) c.earlier).trans
        c.started.validators_size_eq
    unfold PubkeysDistinct
    rw [validatorKeys_eq_of_prefix_size frame.pubkeysPrefix size]
    exact start
  -- The key of `x` stays at its index, and the proposer index holds the same key.
  obtain ⟨w, wFound, wKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix (prefixed.trans frame.pubkeysPrefix) found
  obtain ⟨u, uFound, uKey⟩ := c.proposer
  exact distinct.index_eq uFound wFound ((uKey.trans keyEq.symm).trans wKey.symm)

/-- Two slashable attestation data among the signings of two runs have two different roots.

Otherwise the signings of the two runs show a collision of SHA-256. -/
private theorem attestationRoots_ne_or_evidence {g a b : ForkedBeaconState preset}
    -- Two runs, two attestation data, their domains and their roots.
    {one : Run config checks g a} {two : Run config checks g b} {d₁ d₂ : AttestationData}
    {domain₁ domain₂ : Domain} {r₁ r₂ : Root}
    -- The test of slashable votes flags the two data.
    (slashable : isSlashableAttestationData d₁ d₂ = true)
    -- The first datum and its domain are a signing of one of the runs.
    (first : (d₁, domain₁) ∈ attestationSignings one ∪ attestationSignings two)
    -- So are the second datum and its domain.
    (second : (d₂, domain₂) ∈ attestationSignings one ∪ attestationSignings two)
    -- The first datum has the signing root `r₁` in its domain.
    (firstSigned : computeSigningRoot d₁ domain₁ = .ok r₁)
    -- The second datum has the signing root `r₂` in its domain.
    (secondSigned : computeSigningRoot d₂ domain₂ = .ok r₂) :
    -- The two roots differ, or SHA-256 collides in the signing roots of the two runs.
    r₁ ≠ r₂ ∨ SigningEvidence one two := by
  -- The test of slashable votes never flags one datum twice.
  have differ : d₁ ≠ d₂ := by
    rintro rfl
    rw [isSlashableAttestationData_self] at slashable
    exact Bool.false_ne_true slashable
  rcases computeSigningRoot_ne_or_collision (AttestationData.commitmentSized d₁)
      (AttestationData.commitmentSized d₂) differ firstSigned secondSigned with
    differ | ⟨m, mMember, n, nMember, collision⟩
  · exact .inl differ
  · exact .inr (.inl ⟨_, first, _, second, m, mMember, n, nMember, collision⟩)

/-- Two different headers among the signings of two runs have two different roots.

Otherwise the signings of the two runs show a collision of SHA-256. -/
private theorem headerRoots_ne_or_evidence {g a b : ForkedBeaconState preset}
    -- Two runs, two headers, their domains and their roots.
    {one : Run config checks g a} {two : Run config checks g b} {h₁ h₂ : BeaconBlockHeader}
    {domain₁ domain₂ : Domain} {r₁ r₂ : Root}
    -- The two headers differ.
    (differ : h₁ ≠ h₂)
    -- The first header and its domain are a signing of one of the runs.
    (first : (h₁, domain₁) ∈ headerSignings one ∪ headerSignings two)
    -- So are the second header and its domain.
    (second : (h₂, domain₂) ∈ headerSignings one ∪ headerSignings two)
    -- The first header has the signing root `r₁` in its domain.
    (firstSigned : computeSigningRoot h₁ domain₁ = .ok r₁)
    -- The second header has the signing root `r₂` in its domain.
    (secondSigned : computeSigningRoot h₂ domain₂ = .ok r₂) :
    -- The two roots differ, or SHA-256 collides in the signing roots of the two runs.
    r₁ ≠ r₂ ∨ SigningEvidence one two := by
  rcases computeSigningRoot_ne_or_collision (BeaconBlockHeader.commitmentSized h₁)
      (BeaconBlockHeader.commitmentSized h₂) differ firstSigned secondSigned with
    differ | ⟨m, mMember, n, nMember, collision⟩
  · exact .inl differ
  · exact .inr (.inr ⟨_, first, _, second, m, mMember, n, nMember, collision⟩)

/-- A slashing that a tail of a run applied gives the key two signed conflicting objects. -/
theorem signedConflict_of_slashingEvidence {g x z a b : ForkedBeaconState preset}
    -- The run reaches `x` from a genesis built from deposits.
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    {signed : BLSPubkey → ByteArray → Prop} {key : BLSPubkey} {i : Nat} {v : Validator}
    -- The validator at index `i` of `x` is `v`.
    (found : x.state.validators.data[i]? = some v)
    -- The key is that of `v`.
    (keyEq : v.pubkey = key)
    -- The owners hold the registrations of the run, which derives no colliding legacy keys.
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    -- A tail from `x` does not cross into Izar.
    (tail : Run config checks x z) (within : IzarUncrossed x.fork z.fork)
    -- The tail applied a slashing that names the key.
    (evidence : tail.SlashingEvidence key)
    -- The run from genesis accepted no vote from Izar to PQ, where a vote carries no signature.
    (votesTail : VoteChecksSigned (shared.append tail))
    -- No aggregate call of the run from genesis accepted a forgery under `signed`.
    (votes : checks.AggregateSoundOn (· ∈ aggregateCalls (shared.append tail)) signed)
    -- No XMSS vote call of that run accepted a forgery under `signed`.
    (pqVotes : XmssVoteSoundOn checks (xmssVoteCalls (shared.append tail)) signed)
    -- No header call of the run from genesis accepted a forgery under `signed`.
    (headers : checks.VerifySoundOn (· ∈ verifyCalls (shared.append tail)) signed)
    -- No XMSS header call of that run accepted a forgery under `signed`.
    (pqHeader : XmssVoteSoundOn checks (xmssHeaderCalls (shared.append tail)) signed)
    {left : Run config checks g a} {right : Run config checks g b}
    -- The attestation signings of the tail lie among those of two runs `left` and `right`.
    (votesIn : attestationSignings (shared.append tail) ⊆
      attestationSignings left ∪ attestationSignings right)
    -- The header signings of the tail lie among those of the two runs.
    (headersIn : headerSignings (shared.append tail) ⊆ headerSignings left ∪ headerSignings right) :
    -- The key signed two conflicting objects at two different signing roots.
    SignedConflict config g.state.genesisValidatorsRoot x signed key ∨
      -- Otherwise SHA-256 collides in the signing roots of the two runs from the genesis.
      SigningEvidence left right := by
  rcases checked_of_slashingEvidence evidence with ⟨one, two, conflict⟩ | ⟨c, conflict⟩
  · obtain ⟨f₁, read₁⟩ := (one.lift shared).versionAt genesis one.indexed.data.target.epoch
    obtain ⟨f₂, read₂⟩ := (two.lift shared).versionAt genesis two.indexed.data.target.epoch
    obtain ⟨domain₁, r₁, signing₁, rooted₁, first⟩ :=
      (one.lift shared).signedIn (votesTail _ _) votes pqVotes
    obtain ⟨domain₂, r₂, signing₂, rooted₂, second⟩ :=
      (two.lift shared).signedIn (votesTail _ _) votes pqVotes
    simp only [AttestationCheck.lift, CheckSite.lift] at first second read₁ read₂
    simp only [AttestationCheck.lift, CheckSite.lift] at signing₁ signing₂ rooted₁ rooted₂
    rw [read₁] at first
    rw [read₂] at second
    -- Equal roots of the two data would show evidence in the signings of the runs.
    rcases attestationRoots_ne_or_evidence conflict (votesIn signing₁) (votesIn signing₂)
      rooted₁ rooted₂ with differ | collides
    · exact .inl (.inl ⟨_, _, f₁, f₂, r₁, r₂, conflict, differ, first, second⟩)
    · exact .inr collides
  · -- The two headers share a slot, so the state reads one version for both.
    obtain ⟨f, read⟩ := (c.lift shared).versionAt genesis
      (computeEpochAtSlot preset c.slashing.signedHeader1.message.slot)
    obtain ⟨domain₁, r₁, signing₁, rooted₁, first⟩ :=
      (c.lift shared).signedIn headers pqHeader c.slashing.signedHeader1 List.mem_cons_self
    obtain ⟨domain₂, r₂, signing₂, rooted₂, second⟩ :=
      (c.lift shared).signedIn headers pqHeader c.slashing.signedHeader2
        (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [HeaderCheck.lift, CheckSite.lift] at first second read
    rw [read] at first
    rw [← conflict.1, read] at second
    -- Equal roots of the two headers would show evidence in the signings of the runs.
    rcases headerRoots_ne_or_evidence conflict.2.2 (headersIn signing₁) (headersIn signing₂)
      rooted₁ rooted₂ with differ | collides
    · refine .inl (.inr ⟨_, _, f, r₁, r₂, conflict.1, conflict.2.1, conflict.2.2, differ,
        ⟨v, ?_, keyEq⟩, first, second⟩)
      rw [c.proposerIndex_eq shared genesis within possessed keys found keyEq]
      exact found
    · exact .inr collides

/-- **A run slashes a validator only if its key signed two conflicting objects.** -/
theorem signedConflict_of_slashed {g x a : ForkedBeaconState preset}
    -- A run reaches `x`, and a tail goes on from `x`.
    (shared : Run config checks g x) (tail : Run config checks x a)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The tail does not cross into Izar.
    (within : IzarUncrossed x.fork a.fork)
    -- The owners hold the registrations up to `x`, which derive no colliding legacy keys.
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    {signed : BLSPubkey → ByteArray → Prop}
    -- No aggregate call of the run from genesis accepted a forgery under `signed`.
    (votes : checks.AggregateSoundOn (· ∈ aggregateCalls (shared.append tail)) signed)
    -- No XMSS vote call of that run accepted a forgery under `signed`.
    (pqVotes : XmssVoteSoundOn checks (xmssVoteCalls (shared.append tail)) signed)
    -- No header call of the run from genesis accepted a forgery under `signed`.
    (headers : checks.VerifySoundOn (· ∈ verifyCalls (shared.append tail)) signed)
    -- No XMSS header call of that run accepted a forgery under `signed`.
    (pqHeader : XmssVoteSoundOn checks (xmssHeaderCalls (shared.append tail)) signed)
    -- A validator `v` is at index `i` of `x`.
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v)
    -- No slashed validator holds the key of `v` at `x`.
    (unslashed : ¬ SlashedAt x.state v.pubkey)
    -- A slashed validator holds that key at the end of the tail.
    (slashed : SlashedAt a.state v.pubkey) :
    -- The key signed two slashable votes, or two different headers of one slot and proposer.
    SignedConflict config g.state.genesisValidatorsRoot x signed v.pubkey ∨
      -- Otherwise SHA-256 collides in the signing roots that the checks of the run compute.
      SigningEvidence (shared.append tail) (shared.append tail) := by
  obtain ⟨w, member, key, flag⟩ := slashed
  rcases tail.slashed_evidence w member flag within with before | evidence
  · exact absurd (key ▸ before) unslashed
  · rw [key] at evidence
    exact signedConflict_of_slashingEvidence shared genesis found rfl possessed keys tail within
      evidence (.of_genesis genesis _) votes pqVotes headers pqHeader
      Set.subset_union_left Set.subset_union_left

/-- Every accountable key signed two different signing roots of two conflicting objects. -/
theorem signedConflict_of_accountable {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The runs start at a genesis from deposits.
    (genesis : Genesis config checks g)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Neither tail crosses into Izar, and the shared prefix derives no colliding legacy keys.
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    -- Neither run accepted a vote from Izar to PQ, where a vote carries no signature.
    (votesA : VoteChecksSigned (shared.append left))
    (votesB : VoteChecksSigned (shared.append right))
    -- A relation that says which key signed which message.
    {signed : BLSPubkey → ByteArray → Prop}
    -- No aggregate call of either run accepted a forgery under `signed`.
    (aggregate : checks.AggregateSoundOn
      -- The assumption covers only the accepted aggregate checks that blocks of the runs made.
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- No XMSS vote call of either run accepted a forgery under `signed`.
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    -- No header call of either run accepted a forgery under `signed`.
    (single : checks.VerifySoundOn
      -- The assumption covers only the accepted header checks that blocks of the runs made.
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- No XMSS header call of either run accepted a forgery under `signed`.
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed)
    -- The key is an unslashed FFG voter key at `x` that is accountable on the two tails.
    {key : BLSPubkey} (member : key ∈ accountableKeys shared left right) :
    -- The key signed two slashable votes, or two different headers of one slot, as proposer at `x`.
    SignedConflict config g.state.genesisValidatorsRoot x signed key ∨
      -- Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) := by
  classical
  obtain ⟨unslashed, accountable⟩ := Finset.mem_filter.mp member
  -- An unslashed key at `x` is the key of a validator at some index of the registry at `x`.
  obtain ⟨i, v, found, keyEq⟩ :
      ∃ (i : Nat) (v : Validator), x.state.validators.data[i]? = some v ∧ v.pubkey = key := by
    simp only [refKeys, justificationKeys, keysAt, Finset.mem_filter, List.mem_toFinset,
      List.mem_filterMap, Option.map_eq_some_iff] at unslashed
    obtain ⟨⟨_, -, v, found, keyEq⟩, -⟩ := unslashed
    exact ⟨_, v, found, keyEq⟩
  rcases accountable with ⟨d₁, d₂, first, second, conflict⟩ | evidence | evidence
  · -- Each accepted vote comes with an accepted aggregate check, so the key signed its data.
    have vote {data : AttestationData}
        (accepted : AcceptedEither (shared.append left) (shared.append right) key data) :
        ∃ (f : Fork) (domain : Domain) (root : Root),
          (data, domain) ∈
            attestationSignings (shared.append left) ∪ attestationSignings (shared.append right) ∧
          computeSigningRoot data domain = .ok root ∧
          SignedIn config g.state.genesisValidatorsRoot signed key
            DOMAIN_BEACON_ATTESTER (config.forkVersion f) data root := by
      rcases accepted with accepted | accepted
      · obtain ⟨c, rfl⟩ := Run.attestationCheck_of_accepted lookahead accepted
        -- The states of the runs hold only versions of the config, so their checks read no other.
        obtain ⟨f, read⟩ := c.versionAt genesis c.indexed.data.target.epoch
        obtain ⟨domain, root, signing, rooted, signs⟩ :=
          c.signedIn (votesA _ c) (fun _ _ _ call => aggregate _ _ _ (.inl call))
            (fun v mem => xmss v (.inl mem))
        exact ⟨f, domain, root, .inl signing, rooted, read ▸ signs⟩
      · obtain ⟨c, rfl⟩ := Run.attestationCheck_of_accepted lookahead accepted
        obtain ⟨f, read⟩ := c.versionAt genesis c.indexed.data.target.epoch
        obtain ⟨domain, root, signing, rooted, signs⟩ :=
          c.signedIn (votesB _ c) (fun _ _ _ call => aggregate _ _ _ (.inr call))
            (fun v mem => xmss v (.inr mem))
        exact ⟨f, domain, root, .inr signing, rooted, read ▸ signs⟩
    obtain ⟨f₁, domain₁, r₁, signing₁, rooted₁, one⟩ := vote first
    obtain ⟨f₂, domain₂, r₂, signing₂, rooted₂, two⟩ := vote second
    -- Equal roots of the two data would show evidence in the signings of the runs.
    rcases attestationRoots_ne_or_evidence conflict signing₁ signing₂ rooted₁ rooted₂ with
      differ | collides
    · exact .inl (.inl ⟨d₁, d₂, f₁, f₂, r₁, r₂, conflict, differ, one, two⟩)
    · exact .inr collides
  · exact signedConflict_of_slashingEvidence shared genesis found keyEq possessed keys left
      withinA evidence votesA (fun _ _ _ call => aggregate _ _ _ (.inl call))
      (fun v mem => xmss v (.inl mem)) (fun _ _ _ call => single _ _ _ (.inl call))
      (fun v mem => pqHeaders v (.inl mem)) Set.subset_union_left Set.subset_union_left
  · exact signedConflict_of_slashingEvidence shared genesis found keyEq possessed keys right
      withinB evidence votesB (fun _ _ _ call => aggregate _ _ _ (.inr call))
      (fun v mem => xmss v (.inr mem)) (fun _ _ _ call => single _ _ _ (.inr call))
      (fun v mem => pqHeaders v (.inr mem)) Set.subset_union_right Set.subset_union_right

/-- The unslashed FFG voter keys at `x` that signed two different roots of two conflicting objects.

The FFG voters are the current core at PQ and the active validators before PQ. -/
noncomputable def signedConflictKeys (config : Config) (genesisRoot : Root)
    (signed : BLSPubkey → ByteArray → Prop) (x : ForkedBeaconState preset) :
    Finset BLSPubkey := by
  classical
  exact (refKeys x.state).filter (SignedConflict config genesisRoot x signed)

/-- Every accountable key is among the keys that signed conflicting objects, or SHA-256 collides. -/
theorem accountableKeys_subset_signedConflictKeys {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The runs start at a genesis from deposits.
    (genesis : Genesis config checks g)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Neither tail crosses into Izar, and the shared prefix derives no colliding legacy keys.
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (possessed : shared.RegistrationsPossessed) (keys : NoLegacyKeyCollision shared)
    -- Neither run accepted a vote from Izar to PQ, where a vote carries no signature.
    (votesA : VoteChecksSigned (shared.append left))
    (votesB : VoteChecksSigned (shared.append right))
    -- A relation that says which key signed which message.
    {signed : BLSPubkey → ByteArray → Prop}
    -- No aggregate call of either run accepted a forgery under `signed`.
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- No XMSS vote call of either run accepted a forgery under `signed`.
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    -- No header call of either run accepted a forgery under `signed`.
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed) :
    -- The accountable keys are among the unslashed FFG voter keys at `x` that signed a conflict.
    accountableKeys shared left right ⊆
        signedConflictKeys config g.state.genesisValidatorsRoot signed x ∨
      -- Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) := by
  classical
  by_cases evidence : SigningEvidence (shared.append left) (shared.append right)
  · exact .inr evidence
  · -- Without evidence, every accountable key signed two conflicting objects.
    refine .inl fun key member => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, ?_⟩
    exact (signedConflict_of_accountable shared left right genesis lookahead withinA withinB
      possessed keys votesA votesB aggregate xmss single pqHeaders member).resolve_right evidence

/-- Direct accountable safety, for the keys that signed conflicting objects. -/
theorem accountable_safety_signed {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run that reaches PQ reaches it in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- The owners hold the registrations of the shared prefix.
    (possessed : shared.RegistrationsPossessed)
    -- The left run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The left finalized epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The finalized checkpoints of the runs conflict.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {signed : BLSPubkey → ByteArray → Prop}
    -- No aggregate call of either run accepted a forgery under `signed`.
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- No XMSS vote call of either run accepted a forgery under `signed`.
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    -- No header call of either run accepted a forgery under `signed`.
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- No XMSS header call of either run accepted a forgery under `signed`.
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed) :
    -- The unslashed FFG voter stake at `x` is at most three times the stake of the signers at `x`.
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) +
        -- Twice the larger drift of the two tails is added to that bound.
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise SHA-256 collides in a header root of the runs, or a header or state root is zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys := by
  classical
  -- No state of a run is at Izar, so a tail that reaches Izar reaches PQ.
  have upgradedIzar : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x := fun late =>
    upgraded (late.imp ((shared.append left).pq_le_of_izar_le genesis)
      ((shared.append right).pq_le_of_izar_le genesis))
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr (.inr keys))
  rcases accountableKeys_subset_signedConflictKeys shared left right genesis parameters.lookahead
    (PqInSharedPrefix.izarUncrossed fun late => upgradedIzar (.inl late))
    (PqInSharedPrefix.izarUncrossed fun late => upgradedIzar (.inr late)) possessed keys
    (.of_genesis genesis _) (.of_genesis genesis _)
    aggregate xmss single pqHeaders with subset | collides
  · rcases accountable_safety shared left right parameters genesis upgradedIzar possessed enoughA
      enoughB ordered conflict with (bound | hashes) | collision
    · -- Each accountable key signed conflicting objects, so the signers hold at least its stake.
      have more := Models.stake_mono (w := effectiveWeight x.state) subset
      exact .inl (by omega)
    · exact .inr (.inl hashes)
    · exact absurd collision keys
  · exact .inr (.inr (.inl collides))

/-- When both runs end before Izar, signed accountable safety needs only the BLS assumptions. -/
theorem accountable_safety_signed_of_beforePq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (ha : a.fork < .izar) (hb : b.fork < .izar)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed) :
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  -- Before PQ the reference voters are the unslashed active keys.
  rw [← refKeys_of_lt x.state (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps)
    (Nat.lt_trans ha (by decide)))]
  refine (accountable_safety_signed shared left right parameters genesis
    (fun late => late.elim (fun l => absurd l (Nat.not_le_of_lt (Nat.lt_trans ha (by decide))))
      (fun l => absurd l (Nat.not_le_of_lt (Nat.lt_trans hb (by decide)))))
    (shared.registrationsPossessed_of_lt_izar
      ((Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) ha)))
    enoughA enoughB ordered conflict
    aggregate (xmssVoteSoundOn_before (shared.append left) (shared.append right)
      (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide)) signed) single
    (by simp [XmssVoteSoundOn, xmssHeaderCalls_before (shared.append left) ha,
      xmssHeaderCalls_before (shared.append right) hb])).imp_right fun rest =>
    rest.imp_right fun rest => rest.resolve_right (NoLegacyKeyCollision.of_lt_pq shared
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) ha))

/-- The one-third form of direct accountable safety, for the signers of conflicting objects. -/
theorem accountable_safety_signed_third {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run that reaches PQ reaches it in the shared prefix.
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    -- The owners hold the registrations of the shared prefix.
    (possessed : shared.RegistrationsPossessed)
    -- The left run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The left finalized epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The finalized checkpoints of the runs conflict.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {signed : BLSPubkey → ByteArray → Prop}
    -- No aggregate call of either run accepted a forgery under `signed`.
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- No XMSS vote call of either run accepted a forgery under `signed`.
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    -- No header call of either run accepted a forgery under `signed`.
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- No XMSS header call of either run accepted a forgery under `signed`.
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed)
    -- Each state `u` of the left tail, `x` included, keeps the keys and has recent keys active.
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        -- The current epoch of `u` is at most one past the later finalized epoch.
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    -- Each state `u` of the right tail, `x` included, keeps the keys and has recent keys active.
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        -- The current epoch of `u` is at most one past the later finalized epoch.
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    -- The signers hold at least a third of the unslashed FFG voter stake at `x`.
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) ∨
      -- Otherwise SHA-256 collides in a header root of the runs, or a header or state root is zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys := by
  classical
  -- No state of a run is at Izar, so a tail that reaches Izar reaches PQ.
  have upgradedIzar : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x := fun late =>
    upgraded (late.imp ((shared.append left).pq_le_of_izar_le genesis)
      ((shared.append right).pq_le_of_izar_le genesis))
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr (.inr keys))
  rcases accountableKeys_subset_signedConflictKeys shared left right genesis parameters.lookahead
    (PqInSharedPrefix.izarUncrossed fun late => upgradedIzar (.inl late))
    (PqInSharedPrefix.izarUncrossed fun late => upgradedIzar (.inr late)) possessed keys
    (.of_genesis genesis _) (.of_genesis genesis _)
    aggregate xmss single pqHeaders with subset | collides
  · rcases accountable_safety_third shared left right parameters genesis upgradedIzar
      possessed enoughA enoughB ordered conflict stableA stableB with bound | hashes | collision
    · -- Each accountable key signed conflicting objects, so the signers hold at least its stake.
      have more := Models.stake_mono (w := effectiveWeight x.state) subset
      exact .inl (by omega)
    · exact .inr (.inl hashes)
    · exact absurd collision keys
  · exact .inr (.inr (.inl collides))

/-- Before Izar, the one-third bound on stable tails needs only the BLS signature assumptions. -/
theorem accountable_safety_signed_third_of_beforePq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (ha : a.fork < .izar) (hb : b.fork < .izar)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The left run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The left finalized epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The finalized checkpoints of the runs conflict.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {signed : BLSPubkey → ByteArray → Prop}
    -- No aggregate call of either run accepted a forgery under `signed`.
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    -- No header call of either run accepted a forgery under `signed`.
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    -- Each state `u` of the left tail, `x` included, keeps the keys and has recent keys active.
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        -- The current epoch of `u` is at most one past the later finalized epoch.
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          -- Its unslashed active keys and balances are those of `x`, less the keys slashed since.
          StableKeys x u)
    -- Each state `u` of the right tail, `x` included, keeps the keys and has recent keys active.
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        -- The current epoch of `u` is at most one past the later finalized epoch.
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          -- Its unslashed active keys and balances are those of `x`, less the keys slashed since.
          StableKeys x u) :
    -- The signers hold at least a third of the unslashed active stake at `x`.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        -- Stable keys leave no drift term beside three times the stake of the signers.
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) ∨
      -- Otherwise SHA-256 collides in a header root of the runs, or a header or state root is zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  -- Before PQ the reference voters are the unslashed active keys.
  rw [← refKeys_of_lt x.state (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps)
    (Nat.lt_trans ha (by decide)))]
  refine (accountable_safety_signed_third shared left right parameters genesis
    (fun late => late.elim (fun l => absurd l (Nat.not_le_of_lt (Nat.lt_trans ha (by decide))))
      (fun l => absurd l (Nat.not_le_of_lt (Nat.lt_trans hb (by decide)))))
    (shared.registrationsPossessed_of_lt_izar
      ((Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) ha)))
    enoughA enoughB ordered conflict
    aggregate (xmssVoteSoundOn_before (shared.append left) (shared.append right)
      (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide)) signed) single
    (by simp [XmssVoteSoundOn, xmssHeaderCalls_before (shared.append left) ha,
      xmssHeaderCalls_before (shared.append right) hb]) stableA stableB).imp_right fun rest =>
    rest.imp_right fun rest => rest.resolve_right (NoLegacyKeyCollision.of_lt_pq shared
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) ha))

/-! ## The deposits of the keys of accepted calls -/

/-- Before Izar, a registry key after a block of a run from genesis is that of a run's deposit. -/
private theorem CheckSite.deposited_after {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, a block of it before Izar, and a key.
    {run : Run config checks g a} (site : CheckSite run) (early : site.fork < .izar)
    {key : BLSPubkey}
    -- The key is in the registry of the state after the block.
    (member : key ∈ validatorKeys site.after) :
    -- Some deposit data has the three facts below.
    ∃ data : DepositData,
      -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  -- The run up to the block reaches the state after it.
  obtain ⟨pre, post, same⟩ := run.contains_split _ site.member
  obtain ⟨data, input, key, accepted⟩ :=
    ((pre.snoc (.block site.engine site.signed site.due site.applied)).depositsWitnessed
      initialized early).keys _ member
  refine ⟨data, input.imp_right fun earlier => ?_, key,
    accepted.resolve_right fun ⟨pq, _⟩ => Nat.not_le_of_lt early pq⟩
  rw [same, Run.deposit_append]
  exact .inl earlier

/-- Before Izar, a registry key before a block of a run from genesis is that of a run's deposit. -/
private theorem CheckSite.deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, a block of it before Izar, and a key.
    {run : Run config checks g a} (site : CheckSite run) (early : site.fork < .izar)
    {key : BLSPubkey}
    -- The key is in the registry of the state before the block.
    (member : key ∈ validatorKeys site.before) :
    -- Some deposit data has the three facts below.
    ∃ data : DepositData,
      -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  -- The block keeps the keys of the registry before it.
  obtain ⟨blockRun, same⟩ := applySignedBlock_steps site.applied
  have kept := (frame_processBlock blockRun.processedOk).pubkeysPrefix
  refine site.deposited_after initialized early ?_
  rw [same]
  exact kept.subset member

/-- A key that a read of the keys of some indices returns is a key of the registry. -/
private theorem mem_validatorKeys_of_mapM_getValidator {fork : Fork}
    {state : BeaconState preset fork} {indices : List ValidatorIndex} {keys : Array BLSPubkey}
    (read : (indices.toArray.mapM fun index => do
        return (← liftAccessor (getValidator state index)).pubkey) = .ok keys)
    {key : BLSPubkey} (member : key ∈ keys) : key ∈ validatorKeys state := by
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray] at read
  cases listed : indices.mapM (fun index =>
      liftAccessor (getValidator state index) >>= fun validator => pure validator.pubkey) with
  | error => rw [listed] at read; cases read
  | ok list =>
    rw [listed] at read
    cases read
    -- The keys are those of the validators that the indices name.
    obtain ⟨-, rfl⟩ := mapM_getValidator_pubkey_eq_ok_iff.mp listed
    obtain ⟨index, -, found⟩ := List.mem_filterMap.mp (List.mem_toArray.mp member)
    simp only [Option.map_eq_some_iff] at found
    obtain ⟨validator, found, rfl⟩ := found
    exact List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩

/-- Each key of an accepted indexed attestation check of a run from genesis is that of a deposit. -/
theorem aggregateCalls_deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is that of an accepted check of an indexed attestation by a block of the run.
    (hcall : call ∈ aggregateCalls run)
    -- The call lists `key`.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- Some deposit data has the three facts below.
    ∃ data : DepositData,
      -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨_, c, called⟩ := hcall
  obtain ⟨early, _, _, keysOk, -, -, -⟩ := indexedCall_eq_some_iff.mp called
  -- The key is read from the registry of the state that the check reads.
  have member := mem_validatorKeys_of_mapM_getValidator keysOk hkey
  -- The steps from the state before the block to that state keep the keys.
  exact c.deposited initialized early (c.validatorKeys_eq ▸ member)

/-- The key of an accepted check of a slashed header of a run from genesis is that of a deposit. -/
theorem verifyCalls_deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : BLSPubkey × ByteArray × BLSSignature}
    -- The call is that of an accepted check of a slashed header by a block of the run.
    (hcall : call ∈ verifyCalls run) :
    -- Some deposit data has the three facts below.
    ∃ data : DepositData,
      -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is the key of the call.
      data.pubkey = call.1 ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨_, c, _, _, called⟩ := hcall
  obtain ⟨early, _, _, _, _, rfl⟩ := headerCall_eq_some_iff.mp called
  -- The key is the one of the proposer in the registry of the state that the check reads.
  obtain ⟨validator, found, rfl⟩ := c.proposer
  have member : validator.pubkey ∈ validatorKeys c.checked :=
    List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩
  -- The proposer slashings before it and the steps before the operations keep the keys.
  have keys : validatorKeys c.checked = validatorKeys c.before :=
    (validatorKeys_eq_of_prefix_size
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) c.earlier).pubkeysPrefix
      (foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
        (fun _ _ _ ok => sameSizes_processProposerSlashing ok) c.earlier).1).trans
      (validatorKeys_eq_of_prefix_size (frame_operationsInput c.started).pubkeysPrefix
        c.started.validators_size_eq)
  exact c.toCheckSite.deposited initialized early (keys ▸ member)

/-- From Gloas, each key of an accepted payload attestation check is that of a deposit. -/
theorem payloadAttestationCalls_deposited {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is that of an accepted check of a payload attestation by a block of the run.
    (hcall : call ∈ payloadAttestationCalls run)
    -- The call lists `key`.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- Some deposit data has the three facts below.
    ∃ data : DepositData,
      -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨c, called⟩ := hcall
  obtain ⟨_, _, keysOk, -, -, -⟩ := indexedPayloadCall_eq_some_iff.mp called
  -- The key is read from the registry of the state that the check reads.
  have member := mem_validatorKeys_of_mapM_getValidator keysOk hkey
  -- The payload attestations keep the state, so that state is the one after the operations.
  obtain ⟨_, _, split, earlier⟩ := c.visits
  -- From Izar a block carries no payload attestation, so the check runs before Izar.
  have early : c.fork < .izar := by
    by_contra late
    have empty : c.signed.message.body.payloadVotes = #[] := by
      simp [BeaconBlockBody.payloadVotes, late]
    simp [empty] at split
  have checkedEq : c.checked = c.operations.result :=
    (foldlM_ok_rel (fun a b : BeaconState preset c.fork => b = a) (fun _ => rfl)
      (fun one two => two.trans one) (fun _ _ _ ok => processPayloadAttestation_eq ok)
      earlier).trans c.operations.result_eq_changed.symm
  -- Those are the operations of the block, and the sync aggregate keeps the keys after them.
  obtain ⟨blockRun, after⟩ := applySignedBlock_steps c.applied
  obtain ⟨block, processed⟩ := processBlock_ok blockRun.processedOk
  have operated : block.operated = c.operations.result := by
    have computed := block.operatedOk
    rw [← OperationsInput.unique c.started (.of_run block.input)] at computed
    simp only [processOperations, c.gloas, ↓reduceDIte,
      processOperationsGloas_eq_result c.operations, Except.ok.injEq] at computed
    exact computed.symm
  refine c.deposited_after initialized early ?_
  rw [after]
  show key ∈ validatorKeys blockRun.processed
  rw [processed]
  exact block.frame_syncAggregate.pubkeysPrefix.subset
    (by rw [operated, ← checkedEq]; exact member)

/-- The committee of an accepted sync check is the current one of a state that the run reaches.

That state is the one before the block of the check. -/
private theorem syncAggregateChecks_currentSyncCommittee {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    (hpair : pair ∈ syncAggregateChecks run) :
    ∃ (c : CheckSite run) (during : .altair ≤ c.fork ∧ c.fork < .izar),
      Nonempty (Run config checks g ⟨c.fork, c.before⟩) ∧
        pair.1 = (c.before.currentSyncCommittee during).value := by
  obtain ⟨c, block, -, during, rfl⟩ := hpair
  -- The steps before the sync aggregate keep the committee of the state before the block.
  have same : block.operated.currentSyncCommittee during = c.before.currentSyncCommittee during :=
    (processOperations_currentSyncCommittee during block.operatedOk).trans
      (OperationsInput.currentSyncCommittee_eq during (.of_run block.input))
  obtain ⟨pre, -, -⟩ := run.contains_split _ c.member
  exact ⟨c, during, ⟨pre⟩, by rw [same]⟩

/-- From Altair, each key of the committee of an accepted sync check is that of a deposit. -/
theorem syncAggregateChecks_deposited {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run)
    {key : BLSPubkey}
    -- The committee holds `key` in some seat.
    (hkey : key ∈ pair.1.pubkeys.toList) :
    -- Some deposit data has the three facts below.
    ∃ data : DepositData,
      -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨c, during, ⟨pre⟩, same⟩ := syncAggregateChecks_currentSyncCommittee hpair
  rw [same] at hkey
  -- On a run from genesis, each key of the current sync committee is in the registry.
  have member := (pre.syncCommittee_keys
    ⟨eth1BlockHash, eth1Timestamp, deposits, phase0, initialized⟩ during).1 key hkey
  exact c.deposited initialized during.2 member

/-- From Altair, the committee of an accepted sync check holds the sum of its keys. -/
theorem syncAggregateChecks_aggregatePubkeys {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run) :
    -- The keys of the committee aggregate to its aggregate key.
    aggregatePubkeys pair.1.pubkeys.toArray = .ok pair.1.aggregatePubkey := by
  obtain ⟨c, during, ⟨pre⟩, same⟩ := syncAggregateChecks_currentSyncCommittee hpair
  rw [same]
  -- On a run from genesis, the aggregate key of the current committee is that of its keys.
  exact (pre.syncCommittee_aggregate
    ⟨eth1BlockHash, eth1Timestamp, deposits, phase0, initialized⟩ during).1

/-- From Altair, with at most half signing, a key that a sync check reads is that of a deposit. -/
theorem syncAggregateChecks_deposited_of_le_half [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run)
    {keys : Array BLSPubkey}
    -- The check reads the keys `keys` for the bits of the aggregate.
    (read : syncParticipantPubkeys pair.1 pair.2.syncCommitteeBits = .ok keys)
    -- At most half of the bits are set.
    (half : pair.2.syncCommitteeBits.bits.toArray.countP id ≤
      preset.SYNC_COMMITTEE_SIZE.toNat / 2)
    -- Those keys hold `key`.
    {key : BLSPubkey} (hkey : key ∈ keys) :
    -- Some deposit data has the three facts below.
    ∃ data : DepositData,
      -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true :=
  -- Those keys are keys of the committee.
  syncAggregateChecks_deposited initialized hpair
    (syncParticipantPubkeys_mem_of_le_half read half hkey)

/-- From Altair, the keys that a sync check reads have the scalar sum of its signers' keys. -/
theorem syncAggregateChecks_keyScalar_sum {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run)
    {keys : Array BLSPubkey}
    -- The check reads the keys `keys`.
    (ok : syncParticipantPubkeys pair.1 pair.2.syncCommitteeBits = .ok keys) :
    -- Their scalars sum to the scalars of the keys of the members whose bit is set.
    (keys.toList.map Signatures.keyScalar).sum =
      ((pair.1.participantKeys pair.2.syncCommitteeBits).toList.map Signatures.keyScalar).sum :=
  -- When those sum to 0, the check may read the encoding of the point at infinity, of scalar 0.
  syncParticipantPubkeys_keyScalar_sum (syncAggregateChecks_aggregatePubkeys initialized hpair) ok

/-- From Altair, the sum of the keys that a sync check reads represents its signers' keys. -/
theorem syncAggregateChecks_represents {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, and a sync committee with a sync aggregate.
    {run : Run config checks g a} {pair : SyncCommittee preset × SyncAggregate preset}
    -- They are those of an accepted sync check by a block of the run.
    (hpair : pair ∈ syncAggregateChecks run)
    {keys : Array BLSPubkey}
    -- The check reads the keys `keys`.
    (ok : syncParticipantPubkeys pair.1 pair.2.syncCommitteeBits = .ok keys)
    -- Those keys have a sum, the point `P`.
    {P : G1} (summed : Signatures.aggregatePubkeyPoint keys = .ok P) :
    -- `P` represents the sum of the scalars of the keys of the members whose bit is set.
    G1.Represents P
      ((pair.1.participantKeys pair.2.syncCommitteeBits).toList.map Signatures.keyScalar).sum :=
  syncParticipantPubkeys_represents (syncAggregateChecks_aggregatePubkeys initialized hpair) ok
    summed

/-- From Altair, each key of a sync aggregate call of a run from genesis is that of a deposit. -/
theorem syncAggregateCalls_deposited {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is that of an accepted sync check by a block of the run.
    (hcall : call ∈ syncAggregateCalls run)
    -- The call lists `key`.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- Some deposit data has the three facts below.
    ∃ data : DepositData,
      -- It is that of a deposit of the genesis, or of a deposit that a block of the run carries.
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      -- Its key is `key`.
      data.pubkey = key ∧
      -- The deposit check accepts its signature.
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨c, block, after, during, called⟩ := hcall
  obtain ⟨_, _, _, -, -, -, rfl⟩ := syncAggregateCall_eq_some_iff.mp called
  -- The key is that of a member of the committee of the accepted sync check of the block.
  exact syncAggregateChecks_deposited initialized ⟨c, block, after, during, rfl⟩
    (SyncCommittee.mem_pubkeys_of_mem_participantKeys hkey)

/-- From Altair, the BLS sync check accepts each sync aggregate call of a run from genesis. -/
theorem syncAggregateCalls_syncAggregateVerify {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- Assume that the run checks signatures with BLS.
    (bls : checks = .bls)
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is a sync aggregate call of the run; it may list no key.
    (hcall : call ∈ syncAggregateCalls run) :
    -- The BLS sync check accepts the call, though the block's own check may read other keys.
    syncAggregateVerify .bls call.1 call.2.1 call.2.2 = true := by
  subst bls
  obtain ⟨c, block, after, during, called⟩ := hcall
  obtain ⟨root, domain, signingRoot, rootOk, domainOk, signingRootOk, rfl⟩ :=
    syncAggregateCall_eq_some_iff.mp called
  -- The sync aggregate step of the block accepted the keys that it reads, on the same root.
  obtain ⟨sync, -⟩ := processSyncAggregate_ok (block.syncedOk during)
  obtain rfl : sync.root = root := Except.ok.inj (sync.rootOk.symm.trans rootOk)
  obtain rfl : sync.domain = domain := Except.ok.inj (sync.domainOk.symm.trans domainOk)
  obtain rfl : sync.signingRoot = signingRoot :=
    Except.ok.inj (sync.signingRootOk.symm.trans signingRootOk)
  -- Those keys and the keys of the signers have one sum, so the check accepts the signers too.
  exact syncAggregateVerify_signers_of_syncParticipantPubkeys
    (syncAggregateChecks_aggregatePubkeys initialized ⟨c, block, after, during, rfl⟩)
    sync.pubkeysOk sync.verified

/-- From Altair, the BLS fast aggregate check accepts each sync aggregate call that lists a key. -/
theorem syncAggregateCalls_fastAggregateVerify {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- Assume that the run checks signatures with BLS.
    (bls : checks = .bls)
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run and a call.
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is a sync aggregate call of the run.
    (hcall : call ∈ syncAggregateCalls run)
    -- The call lists a key.
    (listed : call.1 ≠ #[]) :
    -- The fast aggregate check of BLS accepts its keys, its signing root and its signature.
    SignatureChecks.bls.fastAggregateVerify call.1 call.2.1 call.2.2 = true :=
  (syncAggregateVerify_of_ne_empty listed _ _).symm.trans
    (syncAggregateCalls_syncAggregateVerify bls initialized hcall)

/-- From Altair, each key of a sync aggregate call of a run signed the message of the call. -/
theorem syncAggregateCalls_signed {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- Assume that the run checks signatures with BLS.
    (bls : checks = .bls)
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} {signed : BLSPubkey → ByteArray → Prop}
    -- Assume that the aggregate check accepts no forged sync aggregate call of the run.
    (sound : checks.AggregateSoundOn (· ∈ syncAggregateCalls run) signed)
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The call is a sync aggregate call of the run.
    (hcall : call ∈ syncAggregateCalls run)
    -- The call lists `key`, the key of a member whose bit is set.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- The key signed the message of the call, whichever keys the check of the block read.
    signed key call.2.1 :=
  -- The call lists a key, so the BLS fast aggregate check accepts it.
  sound _ _ _ hcall (bls ▸ syncAggregateCalls_fastAggregateVerify bls initialized hcall
    (Array.ne_empty_of_mem hkey)) key hkey

/-- From Altair through Heze, each block of the run has its sync aggregate call.

Each read of the call succeeds.

The call reads the state after the operations of the block, as the sync check does. -/
theorem syncAggregateCalls_complete {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (c : CheckSite run) (during : .altair ≤ c.fork ∧ c.fork < .izar) :
    ∃ block : BlockRun config checks c.engine c.before c.signed.message, block.result = c.after ∧
      ∃ call ∈ syncAggregateCalls run, syncAggregateCall config block.operated during
        (c.signed.message.body.syncAggregate during) = some call := by
  obtain ⟨blockRun, after⟩ := applySignedBlock_steps c.applied
  obtain ⟨block, processed⟩ := processBlock_ok blockRun.processedOk
  have result : block.result = c.after := (after.trans processed).symm
  -- The sync aggregate step of the block computed the root, the domain and the signing root.
  obtain ⟨sync, -⟩ := processSyncAggregate_ok (block.syncedOk during)
  have called : syncAggregateCall config block.operated during
      (c.signed.message.body.syncAggregate during) = some _ :=
    syncAggregateCall_eq_some_iff.mpr ⟨sync.root, sync.domain, sync.signingRoot, sync.rootOk,
      sync.domainOk, sync.signingRootOk, rfl⟩
  exact ⟨block, result, _, ⟨c, block, result, during, called⟩, called⟩

/-- From Altair, the message of a block's sync aggregate call is over the block's parent root. -/
theorem CheckSite.syncAggregateCall_message {g a : ForkedBeaconState preset}
    -- A run and a block of it.
    {run : Run config checks g a} (c : CheckSite run)
    -- If the first state is past its latest header, it records the header root at the slot before.
    (first : g.state.latestBlockHeader.slot < g.state.slot → ∃ root,
      readCircular g.state.blockRoots.elements (g.state.slot - 1) = .ok root ∧
        SszType.hashTreeRoot g.state.latestBlockHeader = .ok root)
    -- The steps of the block up to the state after it.
    (block : BlockRun config checks c.engine c.before c.signed.message)
    -- The fork of the block is from Altair through Heze.
    {during : .altair ≤ c.fork ∧ c.fork < .izar}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The sync aggregate of the block gives the call `call` at the state after its operations.
    (called : syncAggregateCall config block.operated during
      (c.signed.message.body.syncAggregate during) = some call) :
    -- Some domain and signing root have the facts below.
    ∃ domain root,
      -- The domain is the sync committee domain of the genesis validators root of the run.
      computeDomain config DOMAIN_SYNC_COMMITTEE
        -- The state before the block reads its version, at the epoch of the slot before the block.
        (c.before.forkVersions.versionAt (computeEpochAtSlot preset (c.signed.message.slot - 1)))
        g.state.genesisValidatorsRoot = .ok domain ∧
      -- The message is the signing root of the parent root in that domain, as bytes.
      computeSigningRoot c.signed.message.parentRoot domain = .ok root ∧
      call.2.1 = bytesOfVector root := by
  obtain ⟨recorded, domain, root, rootOk, domainOk, signingRootOk, rfl⟩ :=
    syncAggregateCall_eq_some_iff.mp called
  obtain ⟨pre, -, -⟩ := run.contains_split _ c.member
  -- The block is at the slot of the state before it, after the slot of the latest block header.
  obtain ⟨blockRun, -⟩ := applySignedBlock_steps c.applied
  obtain ⟨atSlot, newer, parentOk⟩ := processBlock_parentRoot blockRun.processedOk
  -- So the slot of the block is at least 1, and `slot - 1` does not wrap.
  rw [atSlot] at newer
  -- So that state records the root of the header at the slot before, as the first state does.
  obtain ⟨parent, read, hashed⟩ :=
    latestBlockHeader_recorded_of_chainSteps pre.chainSteps first newer
  obtain rfl : parent = c.signed.message.parentRoot :=
    Except.ok.inj (hashed.symm.trans parentOk)
  -- The steps before the sync aggregate keep the slot, the block roots and what a domain reads.
  have input := frame_operationsInput (.of_run block.input)
  have operated := frame_processOperations block.operatedOk
  have slot : block.operated.slot = c.before.slot := operated.slot.trans input.slot
  have roots : block.operated.blockRoots = c.before.blockRoots :=
    (payloadInputs_processOperations block.operatedOk).blockRoots.trans input.blockRoots
  have before : Uint64.saturatingSub block.operated.slot 1 = c.signed.message.slot - 1 := by
    have := UInt64.lt_iff_toNat_lt.mp newer
    rw [slot, atSlot, ← UInt64.toNat_inj, Uint64.toNat_saturatingSub,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  -- So the call reads the root that the state before the block records, the parent root.
  rw [before, getBlockRootAtSlot_congr slot roots, atSlot] at rootOk
  obtain rfl : recorded = c.signed.message.parentRoot :=
    Except.ok.inj ((getBlockRootAtSlot_read rootOk).2.symm.trans read)
  simp only [getDomain, Option.getD_some, mapError_ok_iff, before,
    operated.forkVersions.trans input.forkVersions,
    (operated.genesisValidatorsRoot.trans input.genesisValidatorsRoot).trans
      c.genesisValidatorsRoot] at domainOk
  exact ⟨domain, root, domainOk, signingRootOk, rfl⟩

/-- From Altair, each key of a block's sync aggregate call signed its parent root's signing root. -/
theorem CheckSite.syncAggregateCall_signedIn {g a : ForkedBeaconState preset}
    -- The eth1 block hash, its timestamp and the deposits of a genesis.
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The first state is at Phase 0.
    {phase0 : g.fork = .phase0}
    -- Assume that the run checks signatures with BLS.
    (bls : checks = .bls)
    -- The first state is the genesis built from those deposits.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    -- A run, a block of it, and the relation `signed`, all that "signed" means in the conclusion.
    {run : Run config checks g a} (c : CheckSite run) {signed : BLSPubkey → ByteArray → Prop}
    -- Assume that the aggregate check accepts no forged sync aggregate call of the run.
    (sound : checks.AggregateSoundOn (· ∈ syncAggregateCalls run) signed)
    -- The steps of the block up to the state after it.
    (block : BlockRun config checks c.engine c.before c.signed.message)
    -- The fork of the block is from Altair through Heze.
    {during : .altair ≤ c.fork ∧ c.fork < .izar}
    {call : Array BLSPubkey × ByteArray × BLSSignature}
    -- The sync aggregate of the block gives the call `call` at the state after its operations.
    (called : syncAggregateCall config block.operated during
      (c.signed.message.body.syncAggregate during) = some call)
    -- The call lists `key`.
    {key : BLSPubkey} (hkey : key ∈ call.1) :
    -- The key signed the parent root's signing root, in the sync committee domain of the run.
    ∃ root, SignedIn config g.state.genesisValidatorsRoot signed key DOMAIN_SYNC_COMMITTEE
      -- The state before the block reads the version, at the epoch of the slot before the block.
      (c.before.forkVersions.versionAt (computeEpochAtSlot preset (c.signed.message.slot - 1)))
      c.signed.message.parentRoot root := by
  -- The genesis state is at slot 0, so it is not after the slot of its latest header.
  have first : g.state.latestBlockHeader.slot < g.state.slot → ∃ root,
      readCircular g.state.blockRoots.elements (g.state.slot - 1) = .ok root ∧
        SszType.hashTreeRoot g.state.latestBlockHeader = .ok root := fun lt => by
    rw [(initializeBeaconStateFromEth1_checkpoints initialized).1] at lt
    exact absurd lt (UInt64.not_lt.mpr UInt64.zero_le)
  -- The block is after the slot of the latest header before it, so `slot - 1` does not wrap.
  obtain ⟨domain, root, domainOk, rootOk, message⟩ := c.syncAggregateCall_message first block called
  -- Block processing gives one result, so the steps end at the state after the block step.
  obtain ⟨blockRun, after⟩ := applySignedBlock_steps c.applied
  have result : block.result = c.after :=
    (Except.ok.inj ((processBlock_eq_result block).symm.trans blockRun.processedOk)).trans
      after.symm
  -- The key signed the message of the call, which is that signing root as bytes.
  exact ⟨root, domain, domainOk, rootOk, message ▸ syncAggregateCalls_signed bls initialized sound
    ⟨c, block, result, during, called⟩ hkey⟩

/-- From Gloas, each payload attestation of a block of the run has an accepted check and a call. -/
theorem payloadAttestationCalls_complete {g a : ForkedBeaconState preset}
    -- A run and a block of it.
    {run : Run config checks g a} (c : CheckSite run)
    -- The fork of the block is Gloas or later.
    (gloas : .glamsterdam ≤ c.fork)
    {attestation : PayloadAttestation preset}
    -- The block carries the payload attestation `attestation`.
    (member : attestation ∈ c.signed.message.body.payloadVotes.toList) :
    -- The operations of the block run an accepted check on the attestation.
    ∃ check : PayloadAttestationCheck run, check.toCheckSite = c ∧
      -- The check is on `attestation`, and it reads some keys, a domain and a signing root.
      check.attestation = attestation ∧ ∃ keys domain root,
        -- The keys that the check reads, its domain and its signing root.
        (check.indexed.attestingIndices.data.toList.toArray.mapM fun index => do
            return (← liftAccessor (getValidator check.checked index)).pubkey) = .ok keys ∧
          getDomain config check.checked DOMAIN_PTC_ATTESTER
              (some (computeEpochAtSlot preset check.indexed.data.slot)) = .ok domain ∧
          computeSigningRoot check.indexed.data domain = .ok root ∧
          -- Its call is among the payload attestation calls of the run.
          (keys, bytesOfVector root, check.indexed.signature) ∈ payloadAttestationCalls run := by
  -- The block runs its operations from the state at which they start.
  obtain ⟨blockRun, -⟩ := applySignedBlock_steps c.applied
  obtain ⟨block, -⟩ := processBlock_ok blockRun.processedOk
  have computed := block.operatedOk
  rw [← OperationsInput.unique c.started (.of_run block.input)] at computed
  obtain ⟨operations, -⟩ := processOperations_steps_of_gloas gloas computed
  -- The fold of the payload attestations runs the check of this one.
  obtain ⟨pre, post, checked, next, split, earlier, checkedOk⟩ :=
    foldlM_ok_of_mem member operations.payloadAttestedOk
  unfold processPayloadAttestation at checkedOk
  -- From Izar the step always fails.
  split at checkedOk
  · simp [throw, throwThe, MonadExceptOf.throw, MonadExcept.throw, bind, Except.bind] at checkedOk
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at checkedOk
  obtain ⟨-, -, -, -, indexed, indexedOk, valid, validOk, -, accept, -⟩ := checkedOk
  subst accept
  let check : PayloadAttestationCheck run :=
    { c with
      gloas := gloas
      operations := operations
      attestation := attestation
      checked := checked
      visits := ⟨pre, post, split, earlier⟩
      indexed := indexed
      indexedOk := indexedOk
      valid := validOk }
  -- The check computed its keys, its domain and its signing root.
  obtain ⟨keys, domain, root, keysOk, domainOk, rootOk, -⟩ :=
    isValidIndexedPayloadAttestation_call validOk
  exact ⟨check, rfl, rfl, keys, domain, root, keysOk, domainOk, rootOk,
    check, indexedPayloadCall_eq_some_iff.mpr ⟨domain, root, keysOk, domainOk, rootOk, rfl⟩⟩

end EthLib.Consensus.DirectSafety
