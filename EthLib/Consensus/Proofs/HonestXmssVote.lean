module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
public import EthLib.Consensus.Proofs.HonestXmssSigner

/-!
# Proofs: a store reads an honest leanXMSS vote with the real signature check

`VoteAt` asks that the store of an honest voter reads its vote, signature included.

From PQ, take a vote with one signature, made with the voter's registered key.

The store reads it when it obtains the state of the target.

That state must also name the voter alone and give the same signing domain.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Cryptography.Xmss.SingleTree

variable {preset : Preset} {fork : Fork} {config : Config}

/-- From PQ, a store reads the vote that one validator signs, as the vote of that validator alone.

In an execution whose checks are the real ones, `.bls`, this gives `reads` and `alone` of `VoteAt`.
-/
theorem exists_readsAttestation_of_xmssSign {store withTarget : Store preset fork}
    {attestation : Attestation preset fork} {signer targetState : BeaconState preset fork}
    {v : ValidatorIndex} {validator : Validator} {leaves : KeyLeaves} {privkey : Bytes32}
    -- The fork is PQ, the last one.
    {leafIndex : UInt64} {signature : XMSSSignature} (pq : .pq ≤ fork)
    -- Storing the state of the target gives `withTarget`.
    (stored : store.storeTargetCheckpointState config .bls attestation.data.target =
      .ok withTarget)
    -- The state of the target is `targetState`.
    (target : withTarget.checkpointState attestation.data.target = .ok targetState)
    -- In that state, the bits of the attestation name `v` alone.
    (attesting : getAttestingIndices targetState attestation = .ok [v])
    -- In that state, `v` names `validator`.
    (found : getValidator targetState v = .ok validator)
    -- Its registered key is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The state of the signer and `targetState` read one fork version at the target epoch.
    (version : signer.forkVersions.versionAt attestation.data.target.epoch =
      targetState.forkVersions.versionAt attestation.data.target.epoch)
    -- The two states have the same genesis validators root.
    (chain : signer.genesisValidatorsRoot = targetState.genesisValidatorsRoot)
    -- The attestation carries the one signature `signature`.
    (carried : (attestation.signature.xmss pq).data = #[signature])
    -- The signer makes that signature for the data of the attestation.
    (signed : getAttestationXmssSignature config signer (Nat.le_trans (by decide) pq)
      attestation.data leaves privkey leafIndex = .ok signature) :
    -- The store reads the attestation, with a valid signature.
    ∃ indexed, ReadsAttestation config .bls store attestation indexed ∧
      -- It reads the vote of `v` alone.
      indexed.attestingIndices.data.toList = [v] := by
  obtain ⟨indexed, indexedOk, indices, sameData, sameSignature⟩ :=
    getIndexedAttestation_of_getAttestingIndices attesting
  have alone : indexed.attestingIndices.data.toList = [v] := by rw [indices]
  refine ⟨indexed, ⟨withTarget, targetState, stored, target, indexedOk, ?_⟩, alone⟩
  obtain ⟨root, rootOf, verifies⟩ := xmssSignAtEpoch_verifies version chain registered signed
  obtain ⟨domain, domained, rooted⟩ := bind_ok_iff.mp rootOf
  rw [mapError_ok_iff] at domained rooted
  have sorted : sortedSet [v] = [v] := by simp [sortedSet_eq, keepNew]
  -- The check reads one index, one signature and the registered key of the validator.
  simp only [isValidIndexedAttestation, alone, sorted, sameData, pq, ↓reduceDIte]
  simp [sameSignature, carried, domained, rooted, found, SignatureChecks.bls, verifies,
    liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure]
  -- Each entry of the list of indices passes.
  induction List.finRange indexed.attestingIndices.data.size with
  | nil => simp [pure, Except.pure]
  | cons _ _ rest => exact List.allM_cons.trans rest

end EthLib.Consensus.Models.Network
