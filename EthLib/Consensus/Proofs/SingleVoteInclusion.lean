module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Gossip.CollectorAccepts
import EthLib.Serialization.Proofs.Ssz.Typed.Root

/-!
# Inclusion of honest votes from Izar, without aggregators

From Izar no aggregator joins votes, so each vote reaches the proposer alone.

The proposer builds its attestations with `compute_block_attestations` (izar/validator.md).

[Gasper, Definition 4.2][gasper] idealizes a proposer that includes all new attestations.

Here the proposer's choice and order of votes are assumptions, and so is room for a vote.

The guide's order of priority does not give either.

The fork is PQ, the tag of the complete Izar state.

[gasper]: https://arxiv.org/pdf/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## A vote that one state reads as valid passes the collector at a later state -/

/-- From PQ, a valid indexed attestation of one validator holds its signature of the data. -/
private theorem signed_of_valid {state : BeaconState preset .pq}
    {indexed : IndexedAttestation preset .pq} {v : ValidatorIndex} {signature : XMSSSignature}
    -- The indexed attestation is valid.
    (valid : isValidIndexedAttestation config checks state indexed = .ok true)
    -- The validator is the only one, with this signature.
    (alone : indexed.attestingIndices.data.toList = [v])
    -- It carries this one signature.
    (one : (indexed.signature.xmss (Nat.le_refl _)).data = #[signature]) :
    -- The registry holds the validator.
    ∃ validator domain root, getValidator state v = .ok validator ∧
      -- The attester domain at the target epoch is `domain`.
      getDomain config state DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
        .ok domain ∧
      -- The data has a signing root in that domain.
      computeSigningRoot indexed.data domain = .ok root ∧
      -- The signature verifies under the validator's key.
      checks.xmssVerify validator.xmssPubkey (pqSigningMessage root) signature = true := by
  have pq : Fork.pq ≤ .pq := Nat.le_refl _
  simp only [isValidIndexedAttestation, pq, ↓reduceDIte] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  split at valid
  swap
  · simp [pure, Except.pure] at valid
  simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok] at valid
  obtain ⟨domain, domainOk, root, rootOk, all⟩ := valid
  -- The one signature is checked under the key of the one validator.
  have zero : 0 < indexed.attestingIndices.data.toList.length := by simp [alone]
  obtain ⟨validator, found, passed⟩ :=
    bind_ok_iff.mp (allM_eq_ok_true_iff.mp all ⟨0, zero⟩ (List.mem_finRange _))
  simp only [Fin.getElem_fin, alone, one, List.getElem_singleton, List.getElem_toArray, pure,
    Except.pure, Except.ok.injEq] at found passed
  exact ⟨validator, domain, root, liftAccessor_ok.mp found, domainOk, rootOk, passed⟩

/-- From PQ, `single` is the network form of the vote `att` of `v`.

It has one committee and one signature, and the committee is one of its slot, as gossip checks. -/
structure IsSingleOf (state : BeaconState preset .pq) (att : Attestation preset .pq)
    (v : ValidatorIndex) (single : SingleAttestationPq) : Prop where
  data : single.data = att.data
  attester : single.attesterIndex = v
  committee : getCommitteeIndices (att.committeeBits (by decide)) = [single.committeeIndex]
  signature : (att.signature.xmss (Nat.le_refl _)).data = #[single.signature]
  below : single.committeeIndex <
    getCommitteeCountPerSlot state (computeEpochAtSlot preset att.data.slot)

/-- **The collector takes a vote that an earlier state of the chain reads as valid.**

The earlier state is in the epoch of the vote.

The block state is in that epoch or the next, and the vote's data passes the block checks. -/
theorem collectCheck_of_isSingleOf {base state : BeaconState preset .pq}
    {att : Attestation preset .pq} {indexed : IndexedAttestation preset .pq}
    {v : ValidatorIndex} {single : SingleAttestationPq}
    -- A chain leads from the earlier state to the block state.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨.pq, base⟩ ⟨.pq, state⟩)
    -- The attesting sets of the state name validators of its registry.
    (sets : AttestingSetsInRange state)
    -- The earlier state reads the vote as valid, with one attester.
    (indexedOk : getIndexedAttestation base att = .ok indexed)
    -- That form is valid there, signature included.
    (valid : isValidIndexedAttestation config checks base indexed = .ok true)
    -- Its one attester is `v`.
    (alone : indexed.attestingIndices.data.toList = [v])
    (isSingle : IsSingleOf base att v single)
    -- The earlier state is in the epoch of the vote, and the block state at most one later.
    (inside : computeEpochAtSlot preset att.data.slot = getCurrentEpoch base)
    -- The block state is at most one epoch later.
    (recent : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch base).toNat + 1)
    -- A block on the state can include the data.
    (includable : singleDataIncludable state att.data = .ok true)
    -- Preset facts, all true of mainnet and minimal.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (ring : preset.ATTESTING_SET_EPOCHS = 3)
    -- The buffer of mixes leaves room for the seed lookahead.
    (mixes : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The collector finds the single eligible, at the root of its data.
    ∃ root, collectCheck config checks state single = .ok (some root) := by
  have kept := VoteReadsKept.of_chainSteps steps
  obtain ⟨data, attester, named, signature, below⟩ := isSingle
  have dataEq : indexed.data = att.data ∧ indexed.signature = att.signature := by
    simp only [getIndexedAttestation, indexedAttestationOf, bind_ok_iff] at indexedOk
    obtain ⟨_, -, made⟩ := indexedOk
    split at made
    · cases made; exact ⟨rfl, rfl⟩
    · cases made
  obtain ⟨validator, domain, signingRoot, found, domainOk, rootOk, verified⟩ :=
    signed_of_valid valid alone (by rw [dataEq.2]; exact signature)
  rw [dataEq.1] at domainOk rootOk
  -- The bits of the vote name the voter's seat.
  obtain ⟨signers, read, array⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  have member : v ∈ signers := by
    have : signers = [v] := by simpa [array] using alone
    simp [this]
  obtain ⟨index, committee, bits, committeeOk, seat⟩ :=
    exists_mem_getBeaconCommittee_of_getAttestingIndices read member
  have electra : Fork.pectra ≤ .pq := by decide
  simp only [electra, ↓reduceDIte, named, List.mem_singleton] at bits
  subst bits
  -- The epoch steps up to the block write over no set of the vote's epoch.
  have apart : RingApart base state (computeEpochAtSlot preset att.data.slot) :=
    RingApart.of_window lookahead ring (by rw [inside]; omega) (by rw [inside]; omega)
  obtain ⟨committees, count⟩ := kept.run.committees_count
    (epoch := computeEpochAtSlot preset att.data.slot)
    (by rw [inside]; exact Nat.le_add_right _ _)
    (inside ▸ getCurrentEpoch_le_activityFixedEpoch base) (by rw [inside]; omega) fun _ => apart
  have seated := (committees att.data.slot single.committeeIndex rfl).trans committeeOk
  have inRegistry := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  obtain ⟨root, -, checked⟩ := collectCheck_of_pqSignedDuty (config := config)
    (checks := checks) (s := single) sets
    (by rw [data]; exact includable)
    { inRange := by rw [data, count]; exact below
      counted := by
        rw [data]
        exact getCommitteeCountPerSlotChecked_of_getBeaconCommittee seated
      seated := ⟨committee, by rw [data]; exact seated, attester ▸ seat⟩
      signed := by
        refine ⟨domain, signingRoot, ?_, by rw [data]; exact rootOk, ?_⟩
        · rw [data, ← domainOk]
          simp only [getDomain, kept.signing.forkVersions, kept.signing.genesisValidatorsRoot,
            Option.getD_some]
        · rw [attester, getValidatorXmssPubkey_eq_of_keyFields_prefix kept.keys (by decide)
            inRegistry, getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found]
          exact verified
      rooted := SszType.hashTreeRoot_total (SszType.AlwaysSized.sized _) }
  exact ⟨root, checked⟩

end EthLib.Consensus
