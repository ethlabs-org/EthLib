module

public import EthLib.Consensus.HonestDeposit
public import EthLib.Consensus.Proofs.Transition.DepositLedger
import EthLib.Consensus.Proofs.HonestVrf

/-!
# Proofs: the deposit of the validator guide registers the validator's keys

Izar checks no signature on a deposit, so a new validator takes whatever keys the deposit holds.

The deposit that the validator guide prescribes holds the depositor's own keys.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The first 40 bytes of the signature field are the VRF root. -/
theorem honestDepositSignature_root (vrfRoot : VRFRoot) :
    -- Bytes 0 to 39 of the field give the root back.
    (honestDepositSignature vrfRoot).extract 0 40 = vrfRoot := by
  apply Vector.toList_inj.mp
  simp only [honestDepositSignature, Vector.toList_extract, Vector.toList_append, List.drop_zero]
  exact List.take_left' vrfRoot.length_toList

/-- **From Izar, the deposit that the validator guide prescribes registers the validator's keys.**

A successful request appends its deposit.

In any state of the same fork, if applying that deposit succeeds, one of two cases holds.

If no validator has the key, the deposit adds one with exactly the keys of the request.

If a validator already has the key, the deposit adds none and credits its amount to that validator.

Izar checks no signature on a deposit, so anyone can deposit a key that they know.

If someone else's deposit of the key adds a validator first, the depositor's own tops it up.

The holder may also have received the same key through legacy-key derivation. -/
theorem honestDepositRequest_registers (pq : .izar ≤ fork) (electra : .pectra ≤ fork)
    {key : XMSSPubkey} {vrfSeed withdrawalCredentials : Bytes32} {amount : Gwei} {index : UInt64}
    -- The prefix is not `0x00`, with which a deposit adds no validator.
    (creates : withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    {state queued : BeaconState preset fork}
    -- A block processes the request.
    (requested : processDepositRequest state electra
      (honestDepositRequest key vrfSeed withdrawalCredentials amount index) = .ok queued) :
    -- Let `deposit` be the deposit of the request, at the slot of the state.
    let deposit := requestedDeposit state
      (honestDepositRequest key vrfSeed withdrawalCredentials amount index)
    -- The queue gains that deposit at its end.
    (queued.pendingDeposits electra).data.toList =
        (state.pendingDeposits electra).data.toList ++ [deposit] ∧
      -- Take any step that applies the deposit, from `before` to `after`.
      ∀ {before after : BeaconState preset fork},
        applyPendingDeposit config checks before deposit = .ok after →
        -- Either no validator has the key, and one is added at the end of the registry.
        ((∀ other ∈ before.validators.data, other.pubkey ≠ requestPubkey key) ∧
          ∃ validator : Validator,
            after.validators.data = before.validators.data.push validator ∧
            -- It has the XMSS key and the VRF root of the depositor.
            validator.pubkey = requestPubkey key ∧ validator.xmssPubkey = key ∧
            validator.vrfRoot = computeVrfRoot vrfSeed ∧
            -- So each VRF proof of the depositor's seed is valid for it.
            (∀ slot : Slot, slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat →
              isValidVrfProof validator.vrfRoot slot (computeVrfProof vrfSeed slot) = true) ∧
            -- Its address and sweep threshold are those of the credentials.
            validator.executionAddress = depositExecutionAddress withdrawalCredentials ∧
            validator.maxEffectiveBalance =
              getDepositMaxEffectiveBalance preset withdrawalCredentials ∧
            -- It is not slashed or exiting.
            validator.slashed = false ∧ validator.exitEpoch = FAR_FUTURE_EPOCH) ∨
        -- Or a validator has the key, its balance gains the amount, and the registry stays.
        ∃ (position : ValidatorIndex) (holder : Validator),
          before.validators.data[position.toNat]? = some holder ∧
          holder.pubkey = requestPubkey key ∧
          increaseBalance before position amount = .ok after ∧
          after.validators = before.validators := by
  intro deposit
  have current : isLegacyPubkey deposit.pubkey.bytes = false := isLegacyPubkey_requestPubkey key
  -- The deposit names its validator by the key itself, whatever its credentials.
  have record : validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials =
      requestPubkey key := by
    simp only [validatorDepositRecordPubkey, pq, ↓reduceIte]
    exact congrArg requestPubkey (computeValidatorDepositPubkey_requestPubkey key _)
  refine ⟨processDepositRequest_pq_xmss_appended electra pq current requested,
    fun {before after} applied => ?_⟩
  cases located : depositTargetPosition before deposit.pubkey deposit.withdrawalCredentials with
  | some position =>
    obtain ⟨index, converted, raised⟩ := applyPendingDeposit_known_increase located applied
    obtain ⟨inside, found, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    refine .inr ⟨index, before.validators.data[position], ?_, ?_, raised,
      increaseBalance_validators raised⟩
    · rw [converted]
      exact Array.getElem?_eq_getElem inside
    · rw [record] at found
      exact beq_iff_eq.mp found
  | none =>
    refine .inl ⟨?_, ?_⟩
    · intro other member same
      refine validatorDepositRecordPubkey_not_mem located ?_
      rw [record, ← same]
      exact List.mem_map_of_mem (Array.mem_toList_iff.mpr member)
    obtain ⟨added, addedOk, ⟨-, rfl⟩ | ⟨legacy, -⟩⟩ :=
      applyPendingDeposit_new_pq pq located creates applied
    swap
    · exact absurd (current.symm.trans legacy) (by decide)
    have xmss : (depositRecordKeys fork deposit).1 = key := by
      simp only [depositRecordKeys, pq, ↓reduceIte]
      exact computeValidatorDepositPubkey_requestPubkey key _
    -- The first 40 bytes of the signature field are the VRF root.
    have root : (depositRecordKeys fork deposit).2 = computeVrfRoot vrfSeed := by
      simp only [depositRecordKeys, pq, ↓reduceIte, computeDepositVrfRoot, current,
        Bool.false_eq_true]
      exact honestDepositSignature_root _
    refine ⟨_, addValidatorToRegistry_validators_eq_push addedOk, ?_⟩
    rw [xmss, root, record]
    simp only [validatorOfDeposit, validatorOfRounded, pq, ↓reduceIte, true_and]
    exact ⟨fun slot inTree => isValidVrfProof_computeVrfProof vrfSeed inTree, rfl, rfl, trivial⟩

/-- **From Izar, a new validator accepts a seed's proofs only if its deposit holds the root.**

For a newly added validator, this seed's in-tree proof verifies in exactly one case.

The first 40 bytes of the signature field are then the VRF root of the seed.

The transition does not verify a deposit signature on this path.

The last 56 bytes have no effect. -/
theorem applyPendingDeposit_vrf_iff (pq : .izar ≤ fork) {key : XMSSPubkey} {vrfSeed : Bytes32}
    -- The deposit names an XMSS key, with any other fields.
    {deposit : PendingDeposit} (named : deposit.pubkey = requestPubkey key)
    {before after : BeaconState preset fork} {validator : Validator}
    -- Applying it takes `before` to `after`.
    (applied : applyPendingDeposit config checks before deposit = .ok after)
    -- That adds `validator` at the end of the registry.
    (added : after.validators.data = before.validators.data.push validator)
    -- The slot has a leaf in the tree of the seed.
    {slot : Slot} (inTree : slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    -- The seed's proof for the slot is valid exactly when the field starts with the seed's root.
    isValidVrfProof validator.vrfRoot slot (computeVrfProof vrfSeed slot) = true ↔
      deposit.signature.extract 0 40 = computeVrfRoot vrfSeed := by
  have current : isLegacyPubkey deposit.pubkey.bytes = false := by
    rw [named]
    exact isLegacyPubkey_requestPubkey key
  -- A deposit that adds no validator keeps the size of the registry.
  have grown : after.validators.data ≠ before.validators.data := fun same => by
    simpa using congrArg Array.size (added.symm.trans same)
  have root : validator.vrfRoot = deposit.signature.extract 0 40 := by
    cases located : depositTargetPosition before deposit.pubkey deposit.withdrawalCredentials with
    | some position =>
      exact absurd (congrArg (·.data) (applyPendingDeposit_known located applied).2) grown
    | none =>
      by_cases bls : deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
      · rw [applyPendingDeposit_of_blsCredentials (Nat.le_trans (by decide) pq) located bls]
          at applied
        cases applied
        exact absurd rfl grown
      obtain ⟨registered, addedOk, ⟨-, rfl⟩ | ⟨legacy, -⟩⟩ :=
        applyPendingDeposit_new_pq pq located bls applied
      · have pushed := added.symm.trans (addValidatorToRegistry_validators_eq_push addedOk)
        rw [(Array.push_eq_push.mp pushed).1]
        simp [validatorOfDeposit, validatorOfRounded, depositRecordKeys, pq,
          computeDepositVrfRoot, current]
      · exact absurd (current.symm.trans legacy) (by decide)
  rw [root]
  exact isValidVrfProof_computeVrfProof_iff vrfSeed inTree

end EthLib.Consensus
