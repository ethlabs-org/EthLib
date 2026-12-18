import EthLib.Consensus.Proofs.Transition.RunKeysAt
import EthLib.Consensus.Proofs.Mutators
import Mathlib.Data.Finset.Defs

/-!
# From PQ no validator of a run from genesis holds a BLS public key

This is the control for the PQ-FORK entry on the honest-key premise of a PQ proposal.

It is written for pq-orbit-swarm task 434.

Before that entry, `ProposalConditions.registered` asked for `Signatures.skToPk` at every fork.

- `compress_head_ne_zero`: byte 0 of a compressed `G1` point is never zero.
  The compression flag `0x80` is set, and the point at infinity starts with `0xc0`.
- `skToPk_ne_requestPubkey`: so no BLS public key is the request form of an XMSS key.
  The request form starts with the eight zero bytes of `XMSS_DEPOSIT_PREFIX`.
- `old_registered_false`: from PQ, on a state of a run from genesis, the old premise is false.
  `Run.validators_keysAt` gives each key field the request form.
-/

namespace EthLib.Consensus.PqHonestKeysControl

open Base Cryptography.Bls

/-- Byte 0 of a compressed `G1` point is never zero. -/
theorem compress_head_ne_zero (p : G1) : (G1.compress p)[0] ≠ 0 := by
  unfold G1.compress
  simp only [Id.run]
  split
  · show G1.infinityBytes[0] ≠ 0
    decide
  · split
    · simp only [pure, Vector.getElem_set_self]
      exact (by decide : ∀ b : UInt8, b ||| 128 ||| 32 ≠ 0) _
    · simp only [pure, Vector.getElem_set_self]
      exact (by decide : ∀ b : UInt8, b ||| 128 ≠ 0) _

/-- No BLS public key is the request form of an XMSS key. -/
theorem skToPk_ne_requestPubkey (sk : Signatures.SecretKey) (key : XMSSPubkey) :
    Signatures.skToPk sk ≠ requestPubkey key := by
  intro same
  have head := congrArg (fun pubkey : BLSPubkey => pubkey.bytes[0]) same
  simp only [Signatures.skToPk, Signatures.pointToPubkey, requestPubkey, XMSS_DEPOSIT_PREFIX,
    Vector.getElem_append_left (by decide : 0 < 8), Vector.getElem_replicate] at head
  exact compress_head_ne_zero _ head

/-- From PQ, on a state reached from a genesis state, the old honest-key premise is false.

It fails for any non-empty set of honest validators. -/
theorem old_registered_false {preset : Preset} {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {fork : Fork} {state : BeaconState preset fork}
    (run : Run config checks g ⟨fork, state⟩) (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {honest : Finset ValidatorIndex} {index : ValidatorIndex}
    (member : index ∈ honest)
    {key : ValidatorIndex → Signatures.SecretKey}
    (registered : ∀ index ∈ honest, ∃ validator,
      getValidator state index = .ok validator ∧
        validator.pubkey = Signatures.skToPk (key index)) : False := by
  obtain ⟨validator, found, pubkey⟩ := registered index member
  have listed : validator ∈ state.validators.data :=
    Array.mem_of_getElem? (getValidator_eq_ok_iff.mp found)
  have keys := run.validators_keysAt genesis pq validator listed
  -- The keys are rewritten at the upgrade to Izar, which is at or before PQ.
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  simp only [Validator.KeysAt, izar, ↓reduceIte] at keys
  exact skToPk_ne_requestPubkey _ _ (pubkey.symm.trans keys)

#print axioms old_registered_false

end EthLib.Consensus.PqHonestKeysControl
