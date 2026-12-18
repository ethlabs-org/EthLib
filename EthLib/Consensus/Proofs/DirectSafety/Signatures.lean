module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.ForkVersions
public import EthLib.Consensus.Proofs.Transition.RegisteredDeposits
public import EthLib.Consensus.Proofs.SignatureChecks
import EthLib.Consensus.Proofs.Containers.Misc
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder

/-!
# Signatures of the accountable keys of direct safety

Two runs share a run from genesis to a state `x`, then split into two tails.

Each accountable key signed the signing roots of two conflicting objects.

This assumes sound BLS and XMSS checks on the calls that blocks of the runs made.

They say that none of those checks accepted a forgery.

This module does not show that a block of either run could include a slashing of those keys.

With a signature by the key alone on each data, a separate module shows when a state accepts one.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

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
    · simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok, pure, Except.pure,
        Except.ok.injEq] at valid
      obtain ⟨domain, dom, root, signing, all⟩ := valid
      refine ⟨domain, root, _, dom, signing, ?_, List.all_eq_true.mp all i (List.mem_finRange _)⟩
      simp
    · simp [pure, Except.pure] at valid

/-- A step of a chain keeps the genesis validators root.

A slot keeps it, each upgrade that the slot reaches keeps it, and a block keeps it. -/
theorem genesisValidatorsRoot_chainStep {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) :
    y.state.genesisValidatorsRoot = x.state.genesisValidatorsRoot := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine processUpgrades_induction_due
      (property := fun forked => forked.state.genesisValidatorsRoot =
        x.state.genesisValidatorsRoot)
      (fun _ holds stepOk => (upgradeFrame_upgradeNext stepOk).genesisValidatorsRoot.trans holds)
      ?_ upgraded
    exact (advanceSlot_kept advancedOk).2.1
  | block engine signed _ computed =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    have blockOk := run.processedOk
    exact (frame_processBlock blockOk).genesisValidatorsRoot

/-- Steps of a chain keep the genesis validators root of their first state. -/
theorem genesisValidatorsRoot_chainSteps {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y) :
    y.state.genesisValidatorsRoot = x.state.genesisValidatorsRoot := by
  induction steps with
  | refl => rfl
  | tail _ step ih => exact (genesisValidatorsRoot_chainStep step).trans ih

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

/-- The state before a block of the run has the genesis validators root of the run. -/
theorem CheckSite.genesisValidatorsRoot {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (site : CheckSite run) :
    site.before.genesisValidatorsRoot = g.state.genesisValidatorsRoot := by
  obtain ⟨pre, -, -⟩ := run.contains_split _ site.member
  exact pre.genesisValidatorsRoot

/-- The aggregate calls of the accepted checks of indexed attestations that blocks of the run made.

Each call holds the keys that the check read, its signing root as bytes, and the signature. -/
def aggregateCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (Array BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : AttestationCheck run key, ∃ before : c.fork < .izar, ∃ domain root,
    (c.indexed.attestingIndices.data.toList.toArray.mapM fun index => do
        return (← liftAccessor (getValidator c.checked index)).pubkey) = .ok call.1 ∧
      getDomain config c.checked DOMAIN_BEACON_ATTESTER (some c.indexed.data.target.epoch) =
        .ok domain ∧
      computeSigningRoot c.indexed.data domain = .ok root ∧
      call.2 = (packBytes root, c.indexed.signature.bls before)}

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

/-- With the Izar and PQ fork epochs equal, a run from genesis accepted no vote from Izar to PQ.

No state of the run is at Izar (`Run.fork_ne_izar`). -/
theorem VoteChecksSigned.of_izar_eq_pq (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {g a : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g a) : VoteChecksSigned run := fun _ c => by
  obtain ⟨pre, -, -⟩ := run.contains_split _ c.member
  by_cases early : c.fork < .izar
  · exact .inl early
  · exact .inr (pre.pq_le_of_izar_le schedule genesis (Nat.le_of_not_lt early))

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
    ∃ identity, c.identity = some identity ∧ signed identity (packBytes c.root)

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

Each proposer slashing gives two calls, one for each of its headers. -/
def verifyCalls {g a : ForkedBeaconState preset} (run : Run config checks g a) :
    Set (BLSPubkey × ByteArray × BLSSignature) :=
  {call | ∃ key, ∃ c : HeaderCheck run key, ∃ before : c.fork < .izar,
    ∃ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2], ∃ domain root,
      getDomain config c.checked DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset header.message.slot)) = .ok domain ∧
        computeSigningRoot header.message domain = .ok root ∧
        call = (key, packBytes root, header.signature before)}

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
    computeSigningRoot object domain = .ok root ∧ signed key (packBytes root)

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

/-- An accepted check of an indexed attestation that names `key` is a signature by `key`.

This needs the assumption on the aggregate calls of the run. -/
private theorem AttestationCheck.blsSigned {g a : ForkedBeaconState preset}
    {run : Run config checks g a}
    {key : BLSPubkey} (c : AttestationCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    (before : c.fork < .izar)
    (sound : checks.AggregateSoundOn (· ∈ aggregateCalls run) signed) :
    ∃ domain root, getDomain config c.checked DOMAIN_BEACON_ATTESTER
      (some c.indexed.data.target.epoch) = .ok domain ∧ computeSigningRoot c.indexed.data domain =
      .ok root ∧ signed key (packBytes root) := by
  obtain ⟨pubkeys, domain, root, keysOk, domainOk, rootOk, verified⟩ :=
    isValidIndexedAttestation_signature c.valid before
  -- The call is one of the aggregate calls of the run.
  have call : (pubkeys, packBytes root, c.indexed.signature.bls before) ∈ aggregateCalls run :=
    ⟨key, c, before, domain, root, keysOk, domainOk, rootOk, rfl⟩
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
        signed key (packBytes root) := by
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

/-- Both headers of a checked proposer slashing are signatures by `key`.

This needs the assumption on the header calls of the run. -/
theorem HeaderCheck.signedIn {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {key : BLSPubkey} (c : HeaderCheck run key) {signed : BLSPubkey → ByteArray → Prop}
    (sound : checks.VerifySoundOn (· ∈ verifyCalls run) signed)
    (xmss : XmssVoteSoundOn checks (xmssHeaderCalls run) signed) :
    ∀ header ∈ [c.slashing.signedHeader1, c.slashing.signedHeader2],
      -- Each header and the domain of its check are a signing of the run.
      --
      -- The signed root is the root of that signing.
      ∃ domain root, (header.message, domain) ∈ headerSignings run ∧
        computeSigningRoot header.message domain = .ok root ∧
        -- The key signed the signing root of each header, in the proposer domain of the run.
        --
        -- The version is what the state before the block reads at the epoch of the header's slot.
        SignedIn config g.state.genesisValidatorsRoot signed key DOMAIN_BEACON_PROPOSER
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
  have authenticated : signed key (packBytes root) := by
    by_cases izar : .izar ≤ c.fork
    · let call : XmssVoteCall := ⟨some key, getValidatorXmssPubkey c.checked
        (Nat.le_trans (by decide) izar) header.message.proposerIndex, root,
        header.xmssSignature izar⟩
      have site : call ∈ xmssHeaderCalls run :=
        ⟨key, c, izar, header, member, domain, root, domainOk, rootOk, rfl⟩
      obtain ⟨identity, same, signs⟩ := xmss call site (by simpa [call, izar] using verified)
      exact (Option.some.inj same).symm ▸ signs
    · have before := Nat.lt_of_not_ge izar
      have site : (key, packBytes root, header.signature before) ∈ verifyCalls run :=
        ⟨key, c, before, header, member, domain, root, domainOk, rootOk, rfl⟩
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
    (within : IzarUncrossed x.fork a.fork) (keys : NoLegacyKeyCollision shared) {i : Nat}
    {v : Validator} (found : x.state.validators.data[i]? = some v) (keyEq : v.pubkey = key) :
    c.slashing.signedHeader1.message.proposerIndex.toNat = i := by
  obtain ⟨pre, post, -⟩ := tail.contains_split _ c.member
  have preWithin := ((Run.nil.snoc (.block c.engine c.signed c.due c.applied)).append
    post).izarUncrossed_prefix within
  -- The registry at `x` is a prefix of the registry before the block.
  have prefixed := (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps preWithin).1
  -- The block keeps the keys and their distinctness up to the check.
  have frame : BlockFrame c.before c.checked :=
    (frame_operationsInput c.started).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok) c.earlier)
  have distinct := frame.pubkeysDistinct
    ((shared.append pre).pubkeysDistinct_of_keys genesis (keys.append pre preWithin))
  -- The key of `x` stays at its index, and the proposer index holds the same key.
  obtain ⟨w, wFound, wKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix (prefixed.trans frame.pubkeysPrefix) found
  obtain ⟨u, uFound, uKey⟩ := c.proposer
  exact distinct.index_eq uFound wFound ((uKey.trans keyEq.symm).trans wKey.symm)

/-- Two slashable attestation data among the signings of two runs have two different roots.

Otherwise the signings of the two runs show a collision of SHA-256. -/
private theorem attestationRoots_ne_or_evidence {g a b : ForkedBeaconState preset}
    {one : Run config checks g a} {two : Run config checks g b} {d₁ d₂ : AttestationData}
    {domain₁ domain₂ : Domain} {r₁ r₂ : Root} (slashable : isSlashableAttestationData d₁ d₂ = true)
    (first : (d₁, domain₁) ∈ attestationSignings one ∪ attestationSignings two)
    (second : (d₂, domain₂) ∈ attestationSignings one ∪ attestationSignings two)
    (firstSigned : computeSigningRoot d₁ domain₁ = .ok r₁)
    (secondSigned : computeSigningRoot d₂ domain₂ = .ok r₂) :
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
    {one : Run config checks g a} {two : Run config checks g b} {h₁ h₂ : BeaconBlockHeader}
    {domain₁ domain₂ : Domain} {r₁ r₂ : Root} (differ : h₁ ≠ h₂)
    (first : (h₁, domain₁) ∈ headerSignings one ∪ headerSignings two)
    (second : (h₂, domain₂) ∈ headerSignings one ∪ headerSignings two)
    (firstSigned : computeSigningRoot h₁ domain₁ = .ok r₁)
    (secondSigned : computeSigningRoot h₂ domain₂ = .ok r₂) :
    r₁ ≠ r₂ ∨ SigningEvidence one two := by
  rcases computeSigningRoot_ne_or_collision (BeaconBlockHeader.commitmentSized h₁)
      (BeaconBlockHeader.commitmentSized h₂) differ firstSigned secondSigned with
    differ | ⟨m, mMember, n, nMember, collision⟩
  · exact .inl differ
  · exact .inr (.inr ⟨_, first, _, second, m, mMember, n, nMember, collision⟩)

/-- Every accountable key signed two different signing roots of two conflicting objects.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute. -/
theorem signedConflict_of_accountable {g x a b : ForkedBeaconState preset}
    -- The runs start at a genesis from deposits.
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (genesis : Genesis config checks g)
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Neither tail crosses into Izar, and the shared prefix derives no colliding legacy keys.
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (keys : NoLegacyKeyCollision shared)
    -- Neither run accepted a vote from Izar to PQ, where a vote carries no signature.
    (votesA : VoteChecksSigned (shared.append left))
    (votesB : VoteChecksSigned (shared.append right))
    -- This needs the assumptions on BLS and XMSS calls of both runs.
    --
    -- A check that accepted says nothing about who signed, unless an assumption links the two.
    --
    -- These cover only the accepted signature checks that blocks of the runs made.
    --
    -- For the relation of real signatures, they say that none of those checks accepted a forgery.
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed)
    {key : BLSPubkey} (member : key ∈ accountableKeys shared left right) :
    -- The objects are two attestation data that the test of slashable votes flags.
    --
    -- Or they are two headers of one slot.
    --
    -- The proposer index of the two headers holds the key at `x`.
    --
    -- The states of the runs hold only versions of the config, so their checks read no other.
    --
    -- The two signed roots of a pair differ.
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
  -- A slashing in a tail gives two checks of its own, read as checks of the run it ends.
  have fromTail {z : ForkedBeaconState preset} (tail : Run config checks x z)
      (within : IzarUncrossed x.fork z.fork) (evidence : tail.SlashingEvidence key)
      (votesTail : VoteChecksSigned (shared.append tail))
      (votes : checks.AggregateSoundOn (· ∈ aggregateCalls (shared.append tail)) signed)
      (pqVotes : XmssVoteSoundOn checks (xmssVoteCalls (shared.append tail)) signed)
      (headers : checks.VerifySoundOn (· ∈ verifyCalls (shared.append tail)) signed)
      (pqHeader : XmssVoteSoundOn checks (xmssHeaderCalls (shared.append tail)) signed)
      (votesIn : attestationSignings (shared.append tail) ⊆
        attestationSignings (shared.append left) ∪ attestationSignings (shared.append right))
      (headersIn : headerSignings (shared.append tail) ⊆
        headerSignings (shared.append left) ∪ headerSignings (shared.append right)) :
      SignedConflict config g.state.genesisValidatorsRoot x signed key ∨
        SigningEvidence (shared.append left) (shared.append right) := by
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
        (c.lift shared).signedIn headers pqHeader c.slashing.signedHeader1
          List.mem_cons_self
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
        rw [c.proposerIndex_eq shared genesis within keys found keyEq]
        exact found
      · exact .inr collides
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
  · exact fromTail left withinA evidence votesA (fun _ _ _ call => aggregate _ _ _ (.inl call))
      (fun v mem => xmss v (.inl mem))
      (fun _ _ _ call => single _ _ _ (.inl call)) (fun v mem => pqHeaders v (.inl mem)) Set.subset_union_left
      Set.subset_union_left
  · exact fromTail right withinB evidence votesB (fun _ _ _ call => aggregate _ _ _ (.inr call))
      (fun v mem => xmss v (.inr mem))
      (fun _ _ _ call => single _ _ _ (.inr call)) (fun v mem => pqHeaders v (.inr mem)) Set.subset_union_right
      Set.subset_union_right

/-- The unslashed FFG voter keys at `x` that signed two different roots of two conflicting objects.

The FFG voters are the current core at PQ and the active validators before PQ. -/
noncomputable def signedConflictKeys (config : Config) (genesisRoot : Root)
    (signed : BLSPubkey → ByteArray → Prop) (x : ForkedBeaconState preset) :
    Finset BLSPubkey := by
  classical
  exact (refKeys x.state).filter (SignedConflict config genesisRoot x signed)

/-- Every accountable key is among the keys that signed conflicting objects.

Otherwise SHA-256 collides in the signing roots that the checks of the runs compute.

This needs the assumptions on BLS and XMSS calls of both runs.

The runs start at a genesis from deposits, with more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.

Neither tail may cross into PQ.

No two keys of the prefix may derive one legacy key at the PQ upgrade.
-/
theorem accountableKeys_subset_signedConflictKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (genesis : Genesis config checks g)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (withinA : IzarUncrossed x.fork a.fork) (withinB : IzarUncrossed x.fork b.fork)
    (keys : NoLegacyKeyCollision shared) (votesA : VoteChecksSigned (shared.append left))
    (votesB : VoteChecksSigned (shared.append right))
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed) :
    accountableKeys shared left right ⊆
        signedConflictKeys config g.state.genesisValidatorsRoot signed x ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  classical
  by_cases evidence : SigningEvidence (shared.append left) (shared.append right)
  · exact .inr evidence
  · -- Without evidence, every accountable key signed two conflicting objects.
    refine .inl fun key member => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1, ?_⟩
    exact (signedConflict_of_accountable shared left right genesis lookahead withinA withinB keys
      votesA votesB aggregate xmss single pqHeaders member).resolve_right evidence

/-- Direct accountable safety, for the keys that signed conflicting objects.

Its hypotheses are those of direct accountable safety and the signature assumptions.

A run that reaches PQ reaches it in the shared prefix (`PqInSharedPrefix`). -/
theorem accountable_safety_signed {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (upgraded : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized checkpoints of the runs conflict, and the left epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The shared prefix accepted no vote from Izar to PQ, where a vote carries no signature.
    --
    -- With `upgraded`, neither tail can accept one (`VoteChecksSigned.append`).
    (votes : VoteChecksSigned shared)
    -- This needs the assumptions on BLS and XMSS calls of both runs.
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed) :
    -- The unslashed FFG voter stake at `x` is at most three times the stake of those keys at `x`.
    --
    -- Twice the larger drift of the two tails is added.
    --
    -- So those keys hold at least a third of that stake.
    --
    -- Two thirds of the larger drift of the tails are subtracted from that third.
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs.
      --
      -- Or a header or state has root zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys := by
  classical
  -- A tail that ends at Izar or later starts at PQ or later.
  have sides : ∀ {e : ForkedBeaconState preset}, (.izar ≤ e.fork → PqInSharedPrefix x) →
      e.fork < .izar ∨ .pq ≤ x.fork := fun up =>
    (Nat.lt_or_ge _ _).imp id up
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr (.inr keys))
  rcases accountableKeys_subset_signedConflictKeys shared left right genesis parameters.lookahead
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inl late))
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inr late)) keys
    (votes.append left (sides fun late => upgraded (.inl late)))
    (votes.append right (sides fun late => upgraded (.inr late)))
    aggregate xmss single pqHeaders with subset | collides
  · rcases accountable_safety shared left right parameters genesis upgraded enoughA enoughB ordered
      conflict with (bound | hashes) | collision
    · -- Each accountable key signed conflicting objects, so the signers hold at least its stake.
      have more := Models.stake_mono (w := effectiveWeight x.state) subset
      exact .inl (by omega)
    · exact .inr (.inl hashes)
    · exact absurd collision keys
  · exact .inr (.inr (.inl collides))


/-- `accountable_safety_signed` with the Izar and PQ fork epochs equal.

It keeps the antecedent `.pq ≤ a.fork ∨ .pq ≤ b.fork` and takes no premise on the votes.

No state of either run is at Izar, so each accepted vote verifies a signature.

`VoteChecksSigned.of_izar_eq_pq` shows this.

Also, a run that reaches Izar reaches PQ. -/
theorem accountable_safety_signed_of_izar_eq_pq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The Izar and PQ fork epochs are equal.
    (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized checkpoints of the runs conflict, and the left epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- This needs the assumptions on BLS and XMSS calls of both runs.
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed) :
    -- The unslashed FFG voter stake at `x` is at most three times the stake of those keys at `x`.
    --
    -- Twice the larger drift of the two tails is added.
    --
    -- So those keys hold at least a third of that stake.
    --
    -- Two thirds of the larger drift of the tails are subtracted from that third.
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs.
      --
      -- Or a header or state has root zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys :=
  accountable_safety_signed shared left right parameters genesis
    (fun izar => upgraded (izar.imp
      ((shared.append left).pq_le_of_izar_le schedule genesis)
      ((shared.append right).pq_le_of_izar_le schedule genesis)))
    enoughA enoughB ordered conflict (.of_izar_eq_pq schedule genesis _) aggregate xmss single
    pqHeaders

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
    (pqInSharedPrefix_of_lt_izar ha hb) enoughA enoughB ordered conflict
    (.of_lt_izar _ (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) ha))
    aggregate (xmssVoteSoundOn_before (shared.append left) (shared.append right)
      (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide)) signed) single
    (by simp [XmssVoteSoundOn, xmssHeaderCalls_before (shared.append left) ha,
      xmssHeaderCalls_before (shared.append right) hb])).imp_right fun rest =>
    rest.imp_right fun rest => rest.resolve_right (NoLegacyKeyCollision.of_lt_pq shared
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) ha))

/-- Direct accountable safety, for the keys that signed conflicting objects, in its one-third form.

The signers of conflicting objects hold at least a third of the unslashed FFG voter stake at `x`.

Otherwise SHA-256 collides in the root of a header or in a signing root, or a root is zero.

When the unslashed FFG voters stay those of `x` on both tails, the drift is zero. -/
theorem accountable_safety_signed_third {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the signed form, with stable unslashed FFG voters on both tails.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (upgraded : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- The shared prefix accepted no vote from Izar to PQ, where a vote carries no signature.
    --
    -- With `upgraded`, neither tail can accept one (`VoteChecksSigned.append`).
    (votes : VoteChecksSigned shared)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed)
    -- Stability holds up to one epoch past the later finalized epoch, as for the one-third form.
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs.
      --
      -- Or a header or state has root zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys := by
  classical
  -- A tail that ends at Izar or later starts at PQ or later.
  have sides : ∀ {e : ForkedBeaconState preset}, (.izar ≤ e.fork → PqInSharedPrefix x) →
      e.fork < .izar ∨ .pq ≤ x.fork := fun up =>
    (Nat.lt_or_ge _ _).imp id up
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr (.inr keys))
  rcases accountableKeys_subset_signedConflictKeys shared left right genesis parameters.lookahead
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inl late))
    (PqInSharedPrefix.izarUncrossed fun late => upgraded (.inr late)) keys
    (votes.append left (sides fun late => upgraded (.inl late)))
    (votes.append right (sides fun late => upgraded (.inr late)))
    aggregate xmss single pqHeaders with subset | collides
  · rcases accountable_safety_third shared left right parameters genesis upgraded enoughA enoughB
      ordered conflict stableA stableB with bound | hashes | collision
    · -- Each accountable key signed conflicting objects, so the signers hold at least its stake.
      have more := Models.stake_mono (w := effectiveWeight x.state) subset
      exact .inl (by omega)
    · exact .inr (.inl hashes)
    · exact absurd collision keys
  · exact .inr (.inr (.inl collides))


/-- `accountable_safety_signed_third` with the Izar and PQ fork epochs equal.

It keeps the antecedent `.pq ≤ a.fork ∨ .pq ≤ b.fork` and takes no premise on the votes.

`accountable_safety_signed_of_izar_eq_pq` does the same. -/
theorem accountable_safety_signed_third_of_izar_eq_pq {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the signed form, with stable unslashed FFG voters on both tails.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The Izar and PQ fork epochs are equal.
    (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    (upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed)
    -- Stability holds up to one epoch past the later finalized epoch, as for the one-third form.
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) ∨
      -- Otherwise SHA-256 collides in the root of a header of the runs.
      --
      -- Or a header or state has root zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      -- Or SHA-256 collides in the signing roots that the checks of the runs compute.
      SigningEvidence (shared.append left) (shared.append right) ∨
      -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
      LegacyKeyCollision shared.legacyKeys :=
  accountable_safety_signed_third shared left right parameters genesis
    (fun izar => upgraded (izar.imp
      ((shared.append left).pq_le_of_izar_le schedule genesis)
      ((shared.append right).pq_le_of_izar_le schedule genesis)))
    enoughA enoughB ordered conflict (.of_izar_eq_pq schedule genesis _) aggregate xmss single
    pqHeaders stableA stableB

/-- Before Izar, the one-third bound on stable tails needs only the BLS signature assumptions. -/
theorem accountable_safety_signed_third_of_beforePq {g x a b : ForkedBeaconState preset}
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
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 → StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 → StableKeys x u) :
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) := by
  -- Before PQ the reference voters are the unslashed active keys.
  rw [← refKeys_of_lt x.state (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps)
    (Nat.lt_trans ha (by decide)))]
  refine (accountable_safety_signed_third shared left right parameters genesis
    (pqInSharedPrefix_of_lt_izar ha hb) enoughA enoughB ordered conflict
    (.of_lt_izar _ (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) ha))
    aggregate (xmssVoteSoundOn_before (shared.append left) (shared.append right)
      (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide)) signed) single
    (by simp [XmssVoteSoundOn, xmssHeaderCalls_before (shared.append left) ha,
      xmssHeaderCalls_before (shared.append right) hb]) stableA stableB).imp_right fun rest =>
    rest.imp_right fun rest => rest.resolve_right (NoLegacyKeyCollision.of_lt_pq shared
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps left.chainSteps) ha))

/-! ## The deposits of the keys of accepted calls -/

/-- A key of the registry before a block of a run from genesis is the key of a deposit of the run.

The deposit is one of the genesis or one that a block of the run carries.

The deposit check accepts it, since the block is before Izar. -/
private theorem CheckSite.deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} (site : CheckSite run) (early : site.fork < .izar)
    {key : BLSPubkey} (member : key ∈ validatorKeys site.before) :
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      data.pubkey = key ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨pre, post, same⟩ := run.contains_split _ site.member
  obtain ⟨data, input, key, accepted⟩ := (pre.depositsWitnessed initialized early).keys _ member
  refine ⟨data, input.imp_right fun earlier => ?_, key,
    accepted.resolve_right fun ⟨pq, _⟩ => Nat.not_le_of_lt early pq⟩
  rw [same, Run.deposit_append]
  exact .inl (by simp only [Run.Deposit]; exact .inl earlier)

/-- Take an accepted aggregate check of an indexed attestation in a run from genesis.

Each of its keys is the key of a deposit of the run.

The deposit is one of the genesis or one that a block of the run carries.

The deposit check accepts it. -/
theorem aggregateCalls_deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} {call : Array BLSPubkey × ByteArray × BLSSignature}
    (hcall : call ∈ aggregateCalls run) {key : BLSPubkey} (hkey : key ∈ call.1) :
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      data.pubkey = key ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨_, c, early, _, _, keysOk, _, _, _⟩ := hcall
  -- The key is read from the registry of the state that the check reads.
  obtain ⟨index, -, read⟩ := Base.array_mapM_ok_mem keysOk key hkey
  simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at read
  obtain ⟨validator, found, rfl⟩ := read
  have member : validator.pubkey ∈ validatorKeys c.checked :=
    List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (mem_of_getValidator found), rfl⟩
  -- The steps from the state before the block to that state keep the keys.
  have keys : validatorKeys c.checked = validatorKeys c.before :=
    (validatorKeys_eq_of_prefix_size c.site.frame.pubkeysPrefix c.site.sameSizes.1).trans
      (validatorKeys_eq_of_prefix_size (frame_operationsInput c.started).pubkeysPrefix
        c.started.validators_size_eq)
  exact c.deposited initialized early (keys ▸ member)

/-- Take an accepted check of a slashed header in a run from genesis.

Its key is the key of a deposit of the run.

The deposit is one of the genesis or one that a block of the run carries.

The deposit check accepts it. -/
theorem verifyCalls_deposited {g a : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    {run : Run config checks g a} {call : BLSPubkey × ByteArray × BLSSignature}
    (hcall : call ∈ verifyCalls run) :
    ∃ data : DepositData, ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧
      data.pubkey = call.1 ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := by
  obtain ⟨_, c, early, _, _, _, _, _, _, rfl⟩ := hcall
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

end EthLib.Consensus.DirectSafety
