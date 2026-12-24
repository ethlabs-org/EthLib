module

public import EthLib.Consensus.Proofs.HonestAttestationList
public import EthLib.Consensus.Proofs.HonestBlockAttestationCap
public import EthLib.Consensus.Proofs.HonestBlockInput
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.HonestBlockDeposits
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.SyncAggregate

/-!
# Proofs: the block of an honest proposer passes its step in a run

From Altair, the block passes, with its signature and its state root checked.

It carries honest attestations of some committees, or from Electra honest aggregates of slots.

From PQ it carries the groups that the honest collector emits.

On mainnet a block holds at most 128 attestations before Electra, 8 from Electra, and 16 from PQ.

The Phase 0 and Electra beacon chain specifications set them, §Max operations per block.

From Gloas the honest block builds its own payload, and the parent payload carries no request.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The honest attestation of a committee of a recent slot is the same on two states. -/
theorem honestAttestation_eq_of_kept {state input : BeaconState preset fork}
    -- The two states agree on what the attestations read, and `honest` is a set of validators.
    (kept : AttestationReadsKept state input) {honest : Finset ValidatorIndex}
    -- The secret key `key` of each validator index, and data `data`.
    {key : ValidatorIndex → Signatures.SecretKey} {data : AttestationData}
    -- The committee index `committeeIndex`.
    {committeeIndex : CommitteeIndex}
    -- The epoch of the slot of the data is at least the previous epoch of the first state.
    (low : getPreviousEpoch state ≤ computeEpochAtSlot preset data.slot)
    -- It is at most the current epoch of the first state.
    (high : computeEpochAtSlot preset data.slot ≤ getCurrentEpoch state) :
    -- The honest attestation of the committee on the data is the same on both states.
    honestAttestation config input honest key data committeeIndex =
      honestAttestation config state honest key data committeeIndex := by
  -- The committees of the slot of the data are the same on both states.
  have committees : ∀ index, getBeaconCommittee input data.slot index =
      getBeaconCommittee state data.slot index :=
    fun index => kept.committees _ low high data.slot index rfl
  -- The signature reads only the fork versions and the genesis validators root.
  have signature : getAttestationSignature config input = getAttestationSignature config state := by
    funext data key
    unfold getAttestationSignature signAtEpoch getDomain getCurrentEpoch
    rw [kept.forkVersions, kept.genesisValidatorsRoot, kept.slot]
  unfold honestAttestation constructSingleAttestation constructAttestation constructAggregate
    constructAggregateOfSingleAttestations
  simp only [committees, signature]

/-- From Electra, the honest aggregate of a recent slot is the same on two states. -/
theorem honestSlotAggregate_eq_of_kept
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The states `state` and `input` agree on what the attestations read.
    {state input : BeaconState preset fork} (kept : AttestationReadsKept state input)
    -- The honest set `honest` and the secret key `key` of each validator index.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    -- The data `data`.
    {data : AttestationData}
    -- The epoch of the slot of the data is at least the previous epoch of the first state.
    (low : getPreviousEpoch state ≤ computeEpochAtSlot preset data.slot)
    -- It is at most the current epoch of the first state.
    (high : computeEpochAtSlot preset data.slot ≤ getCurrentEpoch state) :
    -- The honest aggregate of the slot on the data is the same on both states.
    honestSlotAggregate electra config input honest key data =
      honestSlotAggregate electra config state honest key data := by
  -- From Izar no message is aggregated, on either state.
  by_cases izar : .izar ≤ fork
  · simp only [honestSlotAggregate, izar, ↓reduceDIte]
  have pq : ¬ .pq ≤ fork := fun pq => izar (Nat.le_trans (by decide) pq)
  -- Before Izar the count of committees reads only the registry.
  have count : ∀ epoch, getCommitteeCountPerSlot input epoch =
      getCommitteeCountPerSlot state epoch := by
    intro epoch
    unfold getCommitteeCountPerSlot getActiveValidatorIndices
    simp only [pq, ↓reduceDIte]
    rw [kept.validators]
  have committees : ∀ index, getBeaconCommittee input data.slot index =
      getBeaconCommittee state data.slot index :=
    fun index => kept.committees _ low high data.slot index rfl
  -- The honest attestation of each committee is the same on both states.
  have attestations : honestAttestation config input honest key data =
      honestAttestation config state honest key data :=
    funext fun _ => honestAttestation_eq_of_kept kept low high
  unfold honestSlotAggregate honestCommittees
  simp only [count, committees, attestations]

/-! ## The sync aggregate of an honest block -/

/-- The sync reward of one member has a value, when the budget leaves room for it. -/
private theorem syncParticipantReward_exists {budget scoreBound : Nat}
    -- The state `state` is within the budget and the bound on inactivity scores.
    {state : BeaconState preset fork} (before : fork < .pq)
    (holds : WithinBudget budget scoreBound state)
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The increment is at most the largest cap of an effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestCapAt fork)
    -- An epoch has a slot.
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The sync committee has a member.
    (members : preset.SYNC_COMMITTEE_SIZE ≠ 0)
    -- The registry is not empty.
    (positive : 0 < state.validators.data.size)
    -- The budget plus 64 base reward bounds per validator fits in 64 bits.
    (fits : budget + state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) < 2 ^ 64) :
    -- The reward of a member of the sync committee has a value.
    ∃ reward, syncParticipantReward state = .ok reward := by
  -- The whole increments of the total active balance are at most twice those of the largest cap.
  --
  -- That bound is for each validator of the registry.
  --
  -- So the weighted base reward is at most four ceilings per validator, which fits.
  obtain ⟨total, totalOk, low, bounded⟩ := getTotalActiveBalance_exists_ok holds.within
    (by have := holds.effectiveBalanceSum_le; omega) (AttestingSetsInRange.of_lt before state)
    (AttestingSetHeld.of_lt before state _)
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le increment scaled low
  have positiveE : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => increment (UInt64.toNat_inj.mp (by simpa using zero))
  have ratio : 1 ≤ preset.largestCapAt fork / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    (Nat.one_le_div_iff positiveE).mpr incrementLe
  -- Each effective balance is at most the largest cap, so their sum is at most that many caps.
  have summed : effectiveBalanceSum state ≤
      state.validators.data.size * preset.largestCapAt fork := by
    simpa [effectiveBalanceSum] using Base.sum_map_le (xs := state.validators.data.toList)
      (f := (·.effectiveBalance.toNat)) fun validator inside =>
        have member : validator ∈ state.validators.data := by simpa using inside
        (UInt64.le_iff_toNat_le.mp (holds.capped validator member)).trans
          (maxEffectiveBalanceAtFork_le_largestCapAt preset fork
            (fun izar => storedBound izar _ member))
  -- The whole increments of the total are at most two for each validator and cap ratio.
  have incrementsLe : total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      2 * (state.validators.data.size *
        (preset.largestCapAt fork / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) := by
    have one : 1 ≤ state.validators.data.size *
        (preset.largestCapAt fork / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rcases bounded with rfl | le
    · rw [Nat.div_self positiveE]
      omega
    · -- The cap is less than one increment more than its whole increments.
      have capLt := Nat.lt_mul_div_succ (preset.largestCapAt fork) positiveE
      have below : state.validators.data.size * preset.largestCapAt fork /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat < state.validators.data.size *
            (preset.largestCapAt fork / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) :=
        (Nat.div_lt_iff_lt_mul positiveE).mpr (by
          rw [Nat.mul_assoc, Nat.mul_comm _ preset.EFFECTIVE_BALANCE_INCREMENT.toNat]
          exact Nat.mul_lt_mul_of_pos_left capLt (by omega))
      have atMost := Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        (le.trans summed)
      rw [Nat.mul_add, Nat.mul_one] at below
      have := Nat.le_mul_of_pos_right state.validators.data.size ratio
      omega
  -- So the base reward of the whole balance is at most two ceilings per validator.
  have baseLe : per.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
      2 * (state.validators.data.size * preset.baseRewardCeilingAt fork) := by
    refine (Nat.mul_le_mul perLe incrementsLe).trans (le_of_eq ?_)
    unfold Preset.baseRewardCeilingAt Preset.baseRewardCeiling
    ring
  have spread : state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) =
      64 * (state.validators.data.size * preset.baseRewardCeilingAt fork) := by ring
  have baseFits : per.toNat * (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64 := by
    rw [UInt64.toNat_div]
    omega
  have weightedFits : (per * (total / preset.EFFECTIVE_BALANCE_INCREMENT)).toNat *
      SYNC_REWARD_WEIGHT.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt baseFits, UInt64.toNat_div,
      show SYNC_REWARD_WEIGHT.toNat = 2 from rfl]
    omega
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [syncParticipantReward, ite_eq_right notPq, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff]
  exact ⟨_, total, totalOk, per, perOk, _,
    Uint64.divChecked_ok_iff.mpr ⟨increment, UInt64.toNat_div _ _⟩, _,
    Uint64.mulChecked_of_lt baseFits, _, Uint64.mulChecked_of_lt weightedFits, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩, _,
    Uint64.divChecked_ok_iff.mpr ⟨slots, UInt64.toNat_div _ _⟩,
    Uint64.divChecked_ok_iff.mpr ⟨members, UInt64.toNat_div _ _⟩⟩

/-- With no bit set, the sync aggregate checks the empty list of keys.

The committee must not be empty, or no bit set would mean that every member signed. -/
private theorem syncParticipantPubkeys_none [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (committee : SyncCommittee preset)
    {bits : Serialization.Ssz.Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    (none : ∀ bit ∈ bits.bits.toList, bit = false) :
    syncParticipantPubkeys committee bits = .ok #[] := by
  have counted : bits.bits.toArray.countP id = 0 :=
    Array.countP_eq_zero.mpr fun bit member => by
      simp [none bit (by simpa using member)]
  have size := NeZero.ne preset.SYNC_COMMITTEE_SIZE.toNat
  unfold syncParticipantPubkeys
  -- No pair of a key and a bit has its bit set, so the list of signing keys is empty.
  have empty : (committee.pubkeys.toArray.zip bits.bits.toArray).filter (·.2) = #[] := by
    refine Array.filter_eq_empty_iff.mpr fun pair member => ?_
    have := none pair.2 (by simpa using (Array.of_mem_zip member).2)
    simp [this]
  simp only [counted, SyncCommittee.participantKeys, empty, Ne.symm size, Nat.not_lt_zero,
    ↓reduceIte, Array.map_empty]
  rfl

/-- Each member that did not sign loses the participant reward.

That passes for members of the registry. -/
private theorem foldlM_applySyncReward_unsigned {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} :
    ∀ (members : List (ValidatorIndex × Bool)) (state : BeaconState preset fork),
      (∀ member ∈ members, member.2 = false ∧ member.1.toNat < state.balances.data.size) →
      ∃ after, members.foldlM (applySyncReward reward proposerReward proposer) state = .ok after
  | [], state, _ => ⟨state, rfl⟩
  | member :: members, state, unsigned => by
    obtain ⟨absent, inside⟩ := unsigned member List.mem_cons_self
    have paid : applySyncReward reward proposerReward proposer state member =
        .ok (state.putBalance member.1.toNat inside
          (Uint64.saturatingSub state.balances.data[member.1.toNat] reward)) :=
      (applySyncReward_ok_iff_of_unsigned absent).mpr (decreaseBalance_eq_ok_iff.mpr ⟨inside, rfl⟩)
    rw [List.foldlM_cons, paid]
    exact foldlM_applySyncReward_unsigned members _ fun other later =>
      ⟨(unsigned other (.tail _ later)).1, by
        simpa [BeaconState.putBalance] using (unsigned other (.tail _ later)).2⟩

/-- A key that a validator of the registry holds names an index of the registry. -/
private theorem validatorIndexOfPubkey_exists {state : BeaconState preset fork}
    {pubkey : BLSPubkey} (within : state.RegistryWithinLimit)
    (held : ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey) :
    ∃ index, validatorIndexOfPubkey state pubkey = .ok index ∧
      index.toNat < state.validators.data.size := by
  unfold validatorIndexOfPubkey
  split
  · rename_i position located
    have there := (Array.findIdx?_eq_some_iff_getElem.mp located).1
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    unfold BeaconState.RegistryWithinLimit at within
    obtain ⟨index, named⟩ := Uint64.exists_toNat_eq (n := position) (by omega)
    refine ⟨index, ?_, by omega⟩
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff]
    exact Uint64.ofNatChecked_ok_iff.mpr ⟨by omega, named⟩
  · rename_i missing
    obtain ⟨validator, member, keyed⟩ := held
    have := Array.findIdx?_eq_none_iff.mp missing validator (by simpa using member)
    simp [keyed] at this

/-- From Altair to Heze, an empty sync aggregate with the point at infinity as signature passes. -/
private theorem processSyncAggregate_none [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The configuration `config` and state `state`, and the fork is Altair or later.
    {config : Config} {state : BeaconState preset fork} (altair : .altair ≤ fork ∧ fork < .izar)
    -- The sync aggregate `aggregate`.
    {aggregate : SyncAggregate preset}
    -- The aggregate sets no bit.
    (none : ∀ bit ∈ aggregate.syncCommitteeBits.bits.toList, bit = false)
    -- Its signature is the point at infinity.
    (infinity : aggregate.syncCommitteeSignature = Signatures.G2_POINT_AT_INFINITY)
    -- The state holds the root of the slot before its own.
    (rooted : ∃ root, getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root)
    -- The reward of a member of the sync committee has a value.
    (rewarded : ∃ reward, syncParticipantReward state = .ok reward)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (keys : ∀ pubkey ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The state has one balance for each validator.
    (matched : BalancesMatch state) :
    -- The sync aggregate step with the BLS checks passes.
    ∃ after, processSyncAggregate config .bls state altair aggregate = .ok after := by
  obtain ⟨root, rootOk⟩ := rooted
  obtain ⟨reward, rewardOk⟩ := rewarded
  obtain ⟨share, shareOk, -⟩ :=
    BlockLedger.syncProposerReward_of_participant rewardOk
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_SYNC_COMMITTEE
    (some (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1)))
  obtain ⟨signingRoot, signed⟩ := computeSigningRoot_total root (AlwaysSized.sized _) domain
  -- Each key of the committee names a validator of the registry.
  obtain ⟨members, membersOk, inside⟩ := mapM_exists_ok_forall
    (f := validatorIndexOfPubkey state)
    (holds := fun index : ValidatorIndex => index.toNat < state.validators.data.size)
    (state.currentSyncCommittee altair).value.pubkeys.toList
    fun pubkey member => validatorIndexOfPubkey_exists within (keys pubkey member)
  -- No member signed, so each pays its reward.
  obtain ⟨after, folded⟩ := foldlM_applySyncReward_unsigned (reward := reward)
    (proposerReward := share) (proposer := getBeaconProposerIndex state)
    (members.toArray.zip aggregate.syncCommitteeBits.bits.toArray).toList state
    fun ⟨index, bit⟩ listed => by
      have pair := List.of_mem_zip (by simpa using listed)
      unfold BalancesMatch at matched
      exact ⟨none bit (by simpa using pair.2), by rw [matched]; exact inside index pair.1⟩
  have arrayMembers : (state.currentSyncCommittee altair).value.pubkeys.toArray.mapM
      (validatorIndexOfPubkey state) = .ok members.toArray := by
    rw [Array.mapM_eq_mapM_toList]
    exact congrArg (List.toArray <$> ·) membersOk
  -- With no key, the signature of the point at infinity passes.
  have verified : ∀ message, syncAggregateVerify .bls #[] message
      aggregate.syncCommitteeSignature = true := fun message =>
    (syncAggregateVerify_empty (bls_fastAggregateVerify_empty _ _)).mpr infinity
  -- The steps above are the values of a run, so the step succeeds with the state after the fold.
  refine ⟨after, processSyncAggregate_eq_result
    { pubkeys := #[], domain, root, signingRoot, reward, proposerReward := share,
      members := members.toArray, next := after,
      pubkeysOk := syncParticipantPubkeys_none _ none, domainOk := domained, rootOk,
      signingRootOk := signed, verified := verified _, rewardOk, proposerRewardOk := shareOk,
      membersOk := arrayMembers, nextOk := ?_ }⟩
  rw [← Array.foldlM_toList]
  exact folded

/-! ## The operations of an honest block -/

/-- From Altair, an attestation step changes only balances, flags and pending payments. -/
private theorem processAttestation_shape {checks : SignatureChecks} {parentSlot : Slot}
    {state after : BeaconState preset fork} {attestation : Attestation preset fork}
    (altair : .altair ≤ fork)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ∃ balances previous current payments, after = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments } := by
  rw [processAttestation_of_altair altair] at computed
  -- The step ends with the proposer reward, and from Gloas then writes the payments.
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  obtain ⟨inside, -, raised⟩ := increaseBalance_eq_ok_iff.mp run.raisedOk
  -- The state after the proposer reward is the state with the new flags and one balance set.
  rw [run.result_writes, raised]
  simp only [setEpochParticipation_eq]
  exact ⟨_, _, _, _, rfl⟩

/-- From Altair, the attestation steps change only balances, flags and pending payments. -/
private theorem foldlM_processAttestation_shape {checks : SignatureChecks} {parentSlot : Slot}
    -- The state `state`, state `after` and attestations `attestations`.
    {state after : BeaconState preset fork} {attestations : List (Attestation preset fork)}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The attestation steps of the list take the state to `after`.
    (computed : attestations.foldlM (processAttestation config checks · parentSlot ·) state =
      .ok after) :
    -- The state after is the state before with new balances, flags and pending payments.
    ∃ balances previous current payments, after = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments } := by
  refine foldlM_ok_invariant (fun now : BeaconState preset fork =>
    ∃ balances previous current payments, now = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments }) ?_
    ⟨state.balances, state.previousEpochParticipation, state.currentEpochParticipation,
      state.builderPendingPayments, rfl⟩
    computed
  rintro _ _ _ ⟨_, _, _, _, rfl⟩ ok
  obtain ⟨balances, previous, current, payments, rfl⟩ := processAttestation_shape altair ok
  exact ⟨balances, previous, current, payments, rfl⟩

/-- The operations of an honest block are its attestation and deposit steps. -/
private theorem processOperations_honest
    -- The proposer state `state`, and the states `input`, `attested` and `deposited`.
    {state input attested deposited : BeaconState preset fork}
    -- The secret key `key`, block `block` and parent slot `parentSlot`.
    {key : Signatures.SecretKey} {block : BeaconBlock preset fork} {parentSlot : Slot}
    -- The block is honest, with its lists other than attestations and deposits empty.
    (honestBlock : HonestBlock config state key block)
    -- Before Heze, the block carries as many deposits as the state before the operations expects.
    (counted : ∀ before : fork < .hegota,
      expectedDepositCount input before = .ok (block.body.deposits before).data.size)
    -- The attestation steps take the state before the operations to `attested`.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config .bls · parentSlot ·) input = .ok attested)
    -- Before Heze, the deposit steps then take `attested` to `deposited`.
    (depositedOk : ∀ before : fork < .hegota, (block.body.deposits before).data.toList.foldlM
      (processDeposit config .bls before) attested = .ok deposited)
    -- From Gloas the state `deposited` is the state `attested`.
    (sameAtGloas : .glamsterdam ≤ fork → deposited = attested)
    -- From PQ the block carries at most the most attestation signatures of a block.
    (signedPq : .pq ≤ fork →
      getAttestationSignatureCount block.body ≤
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    -- From PQ its attestations carry at most the cap of orbit signatures, on the state `attested`.
    (orbitPq : ∀ pq : .pq ≤ fork, ∃ count,
      getOrbitAttestationSignatureCount attested pq block.body = .ok count ∧
        count ≤ preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    -- The operations of the block take the state before them to `deposited`.
    processOperations config .bls input block.body parentSlot = .ok deposited := by
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the lists other than the attestations are empty, and so is each fold over them.
    rw [sameAtGloas gloas]
    let run : OperationsGloasRun config .bls input block.body gloas parentSlot :=
      { proposerSlashed := input, attesterSlashed := input, attested := attested,
        exited := attested, changed := attested, payloadAttested := attested,
        signaturesBounded := fun pq => by
          simp [hasValidSignatureCounts, signedPq pq, getAttesterSlashingSignatureCount,
            honestBlock.attesterSlashings]
        proposerSlashedOk := by rw [honestBlock.proposerSlashings]; rfl
        attesterSlashedOk := by rw [honestBlock.attesterSlashings]; rfl
        attestedOk := attestedOk
        exitedOk := by rw [honestBlock.voluntaryExits]; rfl
        changedOk := by rw [honestBlock.changes]; rfl
        payloadAttestedOk := by rw [honestBlock.payloadAttestations]; rfl
        orbitSignaturesBounded := orbitPq }
    simp only [processOperations, gloas, ↓reduceDIte]
    exact processOperationsGloas_eq_result run
  have beforeGloas : fork < .glamsterdam := Nat.lt_of_not_le gloas
  have beforePq : fork < .pq := Nat.lt_trans beforeGloas (by decide)
  -- Before PQ the body holds its exits, and the honest block carries none.
  have noExits : ∀ before : fork < .izar, (block.body.voluntaryExits before).data = #[] := by
    intro before
    have exits := honestBlock.voluntaryExits
    unfold BeaconBlockBody.exits at exits
    rwa [dite_eq_left before] at exits
  have attestedArray : block.body.attestations.data.foldlM
      (processAttestation config .bls · parentSlot ·) input = .ok attested := by
    rw [← Array.foldlM_toList]
    exact attestedOk
  have depositedArray : ∀ before : fork < .hegota, (block.body.deposits before).data.foldlM
      (processDeposit config .bls before) attested = .ok deposited := fun before => by
    rw [← Array.foldlM_toList]
    exact depositedOk before
  unfold processOperations
  simp only [gloas, ↓reduceDIte, counted, honestBlock.proposerSlashings,
    honestBlock.attesterSlashings, noExits, Array.foldlM_empty, ensure,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, attestedArray, depositedArray]
  -- From Capella the block carries no change of credentials.
  have changed : processBlsToExecutionChanges config .bls deposited block.body =
      .ok deposited := by
    unfold processBlsToExecutionChanges
    split
    · rename_i during
      have empty : (block.body.blsToExecutionChanges during).data = #[] := by
        have changes := honestBlock.changes
        unfold BeaconBlockBody.credentialChanges at changes
        rwa [dite_eq_left during] at changes
      rw [empty]
      rfl
    · rfl
  rw [changed]
  dsimp only
  split
  -- From Electra the block carries no request of the execution layer.
  · rename_i electra
    obtain ⟨deposits, withdrawals, consolidations⟩ :=
      honestBlock.requests ⟨electra, beforeGloas⟩
    unfold processExecutionRequests
    simp only [deposits, withdrawals, consolidations, Array.foldlM_empty, bind, Except.bind, pure,
      Except.pure]
  · rfl

/-- From Altair, the steps of an honest block pass when its attestation steps pass. -/
private theorem processBlock_honestBlock_of_attested
    -- The encoding of a block body is lawful.
    [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee is not empty, and `budget` and `scoreBound` are two bounds.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The state `state` and proposer secret key `proposerKey`.
    {state : BeaconState preset fork} {proposerKey : Signatures.SecretKey}
    -- The block `block` and engine `engine`.
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    -- The block is that of the proposer of the slot, built with its secret key on the state.
    (honestBlock : HonestBlock config state proposerKey block)
    -- The registry holds the proposer as a validator `validator`.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      -- Before Izar, the public key of `validator` is that of the secret key of the proposer.
      (fork < .izar → validator.pubkey = Signatures.skToPk proposerKey) ∧
      -- The validator `validator` is not slashed.
      validator.slashed = false)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- From Izar the slot is below 2 ^ `VRF_TREE_DEPTH`, so the tree of the proposer has its leaf.
    (inTree : .izar ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- Before Heze the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The voting period on the deposit contract fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Before Heze each deposit has a Merkle proof, an input, to the deposit root at its index.
    (proven : ∀ (before : fork < .hegota) (position : Nat)
      (inside : position < (block.body.deposits before).data.size), ∃ leaf,
        hashTreeRoot (block.body.deposits before).data[position].data = .ok leaf ∧
        isValidMerkleBranch leaf (block.body.deposits before).data[position].proof.toList
          (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
          ((state.eth1DepositIndex before).toNat + position)
          (state.eth1Data before).depositRoot = true)
    -- Before Heze the registry has room for each deposit.
    (registryRoom : ∀ before : fork < .hegota, state.validators.data.size +
      (block.body.deposits before).data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Electra and before Heze, the pending deposits have room for each deposit.
    (pendingRoom : ∀ (electra : .pectra ≤ fork) (before : fork < .hegota),
      (state.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
        preset.PENDING_DEPOSITS_LIMIT.toNat)
    -- From Altair the inactivity scores hold one entry for each validator.
    (scores : InactivityScoresMatch state)
    -- From Gloas each count of the body fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas the execution part of the block passes after its header, an assumption.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config .bls engine headed block.body bellatrix = .ok executed)
    -- From Gloas the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config .bls state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (syncKeys : ∀ (during : .altair ≤ fork ∧ fork < .izar),
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The buffer of block roots reaches the first slot of the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- One increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Before PQ, room for a reward share per attestation and 64 reward bounds per validator.
    (room : fork < .pq → budget + block.body.attestations.data.toList.length *
      (state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) < 2 ^ 64)
    -- Before Electra the budget, the shares and the deposit amounts fit in 64 bits.
    (depositRoom : fork < .pectra → ∀ before : fork < .hegota,
      budget + block.body.attestations.data.toList.length * (state.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448) +
          ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum < 2 ^ 64)
    -- From PQ the block carries at most the most attestation signatures of a block.
    (signedPq : .pq ≤ fork →
      getAttestationSignatureCount block.body ≤
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    -- A property of the state after the attestation steps.
    (marks : BeaconState preset fork → Prop)
    -- On each state that keeps what they read and names the proposer, the attestation steps pass.
    (attests : ∀ input, AttestationReadsKept state input →
      getBeaconProposerIndex input = .ok block.proposerIndex →
      -- They leave a state with the property, such as flags of honest members.
      ∃ attested, block.body.attestations.data.toList.foldlM
        (processAttestation config .bls · state.latestBlockHeader.slot ·) input = .ok attested ∧
        marks attested ∧
        -- From PQ the steps keep the budget, raised by what they spend.
        (.pq ≤ fork → ∃ spent, WithinBudget (budget + spent) scoreBound attested ∧
          ParticipationMatches attested) ∧
        -- From PQ the attestations carry at most the cap of orbit signatures, after the steps.
        (∀ pq : .pq ≤ fork, ∃ count,
          getOrbitAttestationSignatureCount attested pq block.body = .ok count ∧
            count ≤ preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)) :
    -- Some state `attested` has the property.
    ∃ after attested, marks attested ∧
      -- The block steps pass with the BLS checks.
      processBlock config .bls engine state block = .ok after ∧
      -- Each target flag of `attested` is also a target flag of the state after the block.
      ∀ current position, TargetFlagAt (recentParticipation attested altair current) position →
        TargetFlagAt (recentParticipation after altair current) position := by
  -- From Gloas the block carries no deposit.
  obtain ⟨proposer, found, pubkey, notSlashed⟩ := owned
  -- The steps before the operations pass, and keep what the attestations and deposits read.
  obtain ⟨input, computed, proposerI, kept, indexI, eth1I, pendingI, scoresI⟩ :=
    stateBeforeOperations_honestBlock_deposits apart honestBlock
      ⟨proposer, found, pubkey, notSlashed⟩ fresh inTree votesRoom periodFits sized executes
      withdraws
  have holdsI := kept.budget _ _ holds
  have slotI := kept.slot
  have validatorsI := kept.validators
  -- The registry holds the proposer, so it is not empty.
  have proposerInside : block.proposerIndex.toNat < state.validators.data.size := by
    unfold getValidator at found
    split at found
    · rename_i located
      exact (Array.getElem?_eq_some_iff.mp located).1
    · cases found
  have participationI : ParticipationMatches input := fun altair => by
    rw [kept.previousParticipation, kept.currentParticipation, validatorsI]
    exact participation altair
  -- The attestation steps pass on the state before the operations.
  obtain ⟨attested, attestedOk, marked, budgeted, orbited⟩ := attests input kept proposerI
  -- The attestation steps keep the budget, raised by what they spend.
  --
  -- Before PQ they spend one reward share for each attestation.
  obtain ⟨spentA, holdsA, participationA, spentA_eq⟩ : ∃ spent,
      WithinBudget (budget + spent) scoreBound attested ∧ ParticipationMatches attested ∧
      (fork < .pq → spent = block.body.attestations.data.toList.length *
        (state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) / 448)) := by
    by_cases pq : .pq ≤ fork
    · obtain ⟨spent, holdsA, participationA⟩ := budgeted pq
      exact ⟨spent, holdsA, participationA, fun before => absurd pq (Nat.not_le_of_lt before)⟩
    · have before : fork < .pq := Nat.lt_of_not_le pq
      obtain ⟨-, holdsA, participationA⟩ := foldlM_processAttestation_withinBudget
        (state := state) altair before increment scaled storedBound (spent := 0) validatorsI
        (by simpa using holdsI) participationI (by simpa using room before) attestedOk
      rw [Nat.zero_add] at holdsA
      exact ⟨_, holdsA, participationA, fun _ => rfl⟩
  have matchedA : BalancesMatch attested := holdsA.matched
  obtain ⟨balances, previous, current, payments, shaped⟩ :=
    foldlM_processAttestation_shape altair attestedOk
  -- The attestation steps keep the registry, the slot and the roots.
  have slotA : attested.slot = state.slot := by rw [shaped]; exact slotI
  have validatorsA : attested.validators = state.validators := by rw [shaped]; exact validatorsI
  have rootsA : attested.blockRoots = state.blockRoots := by rw [shaped]; exact kept.blockRoots
  -- The deposit steps, which Gloas drops, pass and keep what the sync aggregate reads.
  obtain ⟨deposited, operated, frameD, belowD, totalD, withinD⟩ : ∃ deposited,
      processOperations config .bls input block.body state.latestBlockHeader.slot =
        .ok deposited ∧ BlockFrame attested deposited ∧
      ParticipationKeptBelow attested deposited ∧
      getTotalActiveBalance deposited = getTotalActiveBalance attested ∧
      deposited.RegistryWithinLimit := by
    have counted : ∀ before : fork < .hegota,
        expectedDepositCount input before = .ok (block.body.deposits before).data.size :=
      fun before => (kept.deposits before).trans (honestBlock.deposits before)
    by_cases gloas : .glamsterdam ≤ fork
    · -- From Gloas the block carries no deposit, so the operations end with the attestations.
      refine ⟨attested, processOperations_honest honestBlock counted attestedOk
        (fun before => ?_) (fun _ => rfl) signedPq orbited, BlockFrame.refl attested,
        ParticipationKeptBelow.refl attested, rfl, ?_⟩
      · rw [honestBlock.deposits_eq_empty_of_fusaka (Nat.le_trans (by decide) gloas) before]
        rfl
      · unfold BeaconState.RegistryWithinLimit
        rw [validatorsA]
        exact holds.within
    -- The attestation steps keep what the deposits read.
    have indexA : attested.eth1DepositIndex = state.eth1DepositIndex := by
      rw [shaped]
      exact indexI
    have eth1A : ∀ before : fork < .hegota, attested.eth1Data before = state.eth1Data before := by
      rw [shaped]
      exact eth1I
    have pendingA : attested.pendingDeposits = state.pendingDeposits := by
      rw [shaped]
      exact pendingI
    have scoresA : InactivityScoresMatch attested := fun altair => by
      rw [shaped]
      show (input.inactivityScores altair).data.size = input.validators.data.size
      rw [scoresI, validatorsI]
      exact scores altair
    -- The deposit steps accept the deposits that are due, each with its proof.
    have before : fork < .hegota := Nat.lt_trans (Nat.lt_of_not_le gloas) (by decide)
    have indexRoom := expectedDepositCount_index_lt (counted before)
    rw [indexI] at indexRoom
    obtain ⟨deposited, depositedOk, grownD⟩ := foldlM_processDeposit_exists_ok before increment
      (config := config) (checks := .bls)
      (deposits := (block.body.deposits before).data.toList) (state := attested)
      (fun position inside => by
        rw [indexA, eth1A before]
        simpa using proven before position (by simpa using inside))
      (by rw [indexA]; simpa using indexRoom)
      (by rw [validatorsA]; simpa using registryRoom before)
      (fun electra => by rw [pendingA]; simpa using pendingRoom electra before)
      (fun preElectra => by
        have := balanceSum_le_stakeSum matchedA
        have := holdsA.funded
        have := depositRoom preElectra before
        have := spentA_eq (Nat.lt_trans preElectra (by decide))
        -- Before Electra the bound at the fork is the bound of every earlier fork.
        rw [preset.baseRewardCeilingAt_of_lt_izar (Nat.lt_trans preElectra (by decide))] at this
        omega)
      matchedA participationA scoresA
    -- The other operations are empty, so the operations are the attestation and deposit steps.
    have operated := processOperations_honest (parentSlot := state.latestBlockHeader.slot)
      honestBlock counted attestedOk (fun _ => depositedOk)
      (fun later => absurd later gloas)
      (fun later => absurd (Nat.le_trans (by decide) later) gloas)
      (fun later => absurd (Nat.le_trans (by decide) later) gloas)
    obtain ⟨frameD, belowD⟩ := foldlM_processDeposit_kept depositedOk
    refine ⟨deposited, operated, frameD, belowD,
      foldlM_processDeposit_getTotalActiveBalance depositedOk, ?_⟩
    unfold BeaconState.RegistryWithinLimit
    have := registryRoom before
    rw [validatorsA] at grownD
    simp only [Array.length_toList] at grownD
    omega
  -- The deposits keep the flags of the registry before them.
  have flagsD : ∀ current position, TargetFlagAt (recentParticipation attested altair current)
      position → TargetFlagAt (recentParticipation deposited altair current) position := by
    intro current position flag
    obtain ⟨flags, found, set⟩ := flag
    have below : position < attested.validators.data.size := by
      have := (Array.getElem?_eq_some_iff.mp found).1
      have sized := participationA altair
      unfold recentParticipation at this
      split at this <;> omega
    have same := belowD altair position below
    refine ⟨flags, ?_, set⟩
    unfold recentParticipation at found ⊢
    by_cases currentEpoch : current = true
    · rw [ite_eq_left currentEpoch] at found ⊢
      rw [same.2]
      exact found
    · rw [ite_eq_right currentEpoch] at found ⊢
      rw [same.1]
      exact found
  -- From Izar the block has no sync aggregate, so the operations end the block.
  by_cases izar : .izar ≤ fork
  · refine ⟨deposited, attested, marked, ?_, flagsD⟩
    have notBefore : ¬fork < .izar := Nat.not_lt.mpr izar
    simp only [processBlock, altair, ↓reduceDIte, processBlockAltair, computed, operated,
      bind, Except.bind, pure, Except.pure]
    rw [dite_eq_right notBefore]
  have during : .altair ≤ fork ∧ fork < .izar := ⟨altair, Nat.lt_of_not_le izar⟩
  have pq : ¬ .pq ≤ fork := fun pq => izar (Nat.le_trans (by decide) pq)
  -- The deposits keep the slot, the roots and the sync committee.
  have slotD : deposited.slot = state.slot := frameD.slot.trans slotA
  have rootsD : deposited.blockRoots = state.blockRoots := frameD.blockRoots.trans rootsA
  have syncD : deposited.currentSyncCommittee during = state.currentSyncCommittee during :=
    (processOperations_currentSyncCommittee during operated).trans
      (congrFun kept.syncCommittee during)
  -- The state is past its latest block, so the root of the slot before has a value.
  have rootedD : ∃ root,
      getBlockRootAtSlot deposited (Uint64.saturatingSub deposited.slot 1) = .ok root := by
    rw [getBlockRootAtSlot_congr slotD rootsD, slotD]
    have later := UInt64.lt_iff_toNat_lt.mp fresh
    have reach := roots.reach
    have two := roots.twoSlots
    have previousSlot := Uint64.toNat_saturatingSub state.slot 1
    rw [show (1 : UInt64).toNat = 1 from rfl] at previousSlot
    exact getBlockRootAtSlot_exists (by omega) (by omega) (by omega) (by omega)
  -- The reward reads the total active balance, which the deposits and attestations keep.
  have rewardedD : ∃ reward, syncParticipantReward deposited = .ok reward := by
    rw [BlockLedger.syncParticipantReward_congr (a := attested) totalD,
      BlockLedger.syncParticipantReward_congr (a := state) (by
        unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
          getCurrentEpoch
        simp only [pq, ↓reduceDIte]
        rw [validatorsA, slotA])]
    have slots : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
      have := roots.twoSlots
      rw [zero] at this
      simp at this
    have := room (Nat.lt_trans during.2 (by decide))
    -- Before Izar the bounds at the fork are the bounds of every earlier fork.
    have capAt := preset.largestCapAt_of_lt_izar during.2
    have ceilingAt := preset.baseRewardCeilingAt_of_lt_izar during.2
    exact syncParticipantReward_exists (Nat.lt_trans during.2 (by decide)) holds
      (fun izar => absurd izar (Nat.not_le_of_lt during.2)) increment scaled
      (capAt ▸ incrementLe) slots
      Uint64.ne_zero_of_neZero_toNat (by omega) (by omega)
  -- Each key of the sync committee stays the key of a validator, since the registry only grows.
  have keysD : ∀ pubkey ∈ (deposited.currentSyncCommittee during).value.pubkeys.toList,
      ∃ validator ∈ deposited.validators.data.toList, validator.pubkey = pubkey := by
    intro pubkey member
    rw [syncD] at member
    obtain ⟨validator, inside, keyed⟩ := syncKeys during pubkey member
    have listed : pubkey ∈ validatorKeys attested := by
      unfold validatorKeys
      rw [validatorsA]
      exact List.mem_map.mpr ⟨validator, inside, keyed⟩
    exact List.mem_map.mp (frameD.pubkeysPrefix.subset listed)
  obtain ⟨after, synced⟩ := processSyncAggregate_none (config := config) during
    (honestBlock.syncBits during) (honestBlock.syncSignature during) rootedD rewardedD keysD
    withinD (frameD.balancesMatch matchedA)
  refine ⟨after, attested, marked, ?_, ?_⟩
  · obtain ⟨started, rfl⟩ := stateBeforeOperations_ok computed
    -- From Altair to Heze the sync aggregate runs, and gives the state after the block.
    exact processBlock_eq_result ⟨started, deposited, operated, after, fun _ => synced,
      fun early => absurd altair (Nat.not_le_of_lt early), fun later => absurd later izar⟩
  -- The sync aggregate keeps every flag.
  · intro current position flag
    obtain ⟨flags, found, set⟩ := flagsD current position flag
    obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
    exact ⟨flags, found, set⟩

/-- The payments of the state before the operations meet each bound that the first state meets. -/
private theorem paymentRoom_of_kept {state input : BeaconState preset fork}
    -- The two states agree on what the attestations read, and `budget` is a bound.
    (kept : AttestationReadsKept state input) {budget : Nat}
    -- From Gloas, each pending payment of the first state has room for the budget in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64) :
    -- From Gloas, each pending payment of the second state has that room too.
    ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (input.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64 := by
  -- No pending payment gains weight in the steps before the operations.
  intro gloas payment member
  obtain ⟨position, inside, rfl⟩ := List.getElem_of_mem member
  simp only [Vector.length_toList] at inside
  have lower := kept.payments gloas position inside
  have bound := paymentRoom gloas (state.builderPendingPayments gloas).elements[position]
    (by simp)
  simp only [Vector.getElem_toList]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right lower _) bound

/-- From Altair, the steps of an honest block with honest attestations pass. -/
theorem processBlock_honestBlock
    -- The encoding of a block body is lawful.
    [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee is not empty, and `budget` and `scoreBound` are two bounds.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The state at the slot, an honest set, a secret key per validator index and the block.
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {block : BeaconBlock preset fork}
    -- The engine `engine`.
    {engine : ExecutionEngine preset fork}
    -- The block is that of the proposer of the slot, built with its secret key on the state.
    (honestBlock : HonestBlock config state (key block.proposerIndex) block)
    -- The proposer and each honest validator are registered, before Izar with their public keys.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- Before Izar, the public key of `validator` is that of the secret key of that index.
        (fork < .izar → validator.pubkey = Signatures.skToPk (key index)))
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- From Izar the slot is below 2 ^ `VRF_TREE_DEPTH`, so the tree of the proposer has its leaf.
    (inTree : .izar ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- Before Heze the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The voting period on the deposit contract fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Before Heze each deposit has a Merkle proof, an input, to the deposit root at its index.
    (proven : ∀ (before : fork < .hegota) (position : Nat)
      (inside : position < (block.body.deposits before).data.size), ∃ leaf,
        hashTreeRoot (block.body.deposits before).data[position].data = .ok leaf ∧
        isValidMerkleBranch leaf (block.body.deposits before).data[position].proof.toList
          (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
          ((state.eth1DepositIndex before).toNat + position)
          (state.eth1Data before).depositRoot = true)
    -- Before Heze the registry has room for each deposit.
    (registryRoom : ∀ before : fork < .hegota, state.validators.data.size +
      (block.body.deposits before).data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Electra and before Heze, the pending deposits have room for each deposit.
    (pendingRoom : ∀ (electra : .pectra ≤ fork) (before : fork < .hegota),
      (state.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
        preset.PENDING_DEPOSITS_LIMIT.toNat)
    -- From Altair the inactivity scores hold one entry for each validator.
    (scores : InactivityScoresMatch state)
    -- From Gloas each count of the body fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas the execution part of the block passes after its header, an assumption.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config .bls engine headed block.body bellatrix = .ok executed)
    -- From Gloas the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config .bls state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (syncKeys : ∀ (during : .altair ≤ fork ∧ fork < .izar),
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The buffer of block roots reaches the first slot of the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots holds two epochs.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- One increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- From Gloas each pending payment of the builders plus the budget fits in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    -- The votes `votes`, each data with a committee index.
    {votes : List (AttestationData × CommitteeIndex)}
    -- The budget, a reward share per vote and 64 reward bounds per validator fit in 64 bits.
    (room : budget + votes.length * (state.validators.data.size *
      (64 * preset.baseRewardCeilingAt fork) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) < 2 ^ 64)
    -- Before Electra the budget, the shares and the deposit amounts fit in 64 bits.
    (depositRoom : fork < .pectra → ∀ before : fork < .hegota, budget + votes.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum < 2 ^ 64)
    -- The target epoch of each vote is the previous or the current epoch.
    (recent : ∀ vote ∈ votes, vote.1.target.epoch = getPreviousEpoch state ∨
      vote.1.target.epoch = getCurrentEpoch state)
    -- The target epoch of each vote is the epoch of its slot.
    (slotEpoch : ∀ vote ∈ votes, vote.1.target.epoch = computeEpochAtSlot preset vote.1.slot)
    -- Each vote is of a slot before the slot of the state.
    (past : ∀ vote ∈ votes, vote.1.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of each vote.
    (early : ∀ vote ∈ votes,
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- Before Deneb, the slot of the state is at most one epoch after the slot of each vote.
    (deadline : ∀ vote ∈ votes, fork < .dencun →
      state.slot.toNat ≤ vote.1.slot.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The index of each vote follows the rule of its fork.
    (indexed : ∀ vote ∈ votes, if .glamsterdam ≤ fork then
        -- From Gloas the index is below 2.
        vote.1.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state vote.1 = .ok true → vote.1.index = 0)
        -- Before Gloas the index is 0 from Electra, and the committee index before Electra.
      else vote.1.index = if .pectra ≤ fork then 0 else vote.2)
    -- The committee index of each vote is below the count of committees of a slot.
    (below : ∀ vote ∈ votes, vote.2 < getCommitteeCountPerSlot state vote.1.target.epoch)
    -- The source of each vote is the justified checkpoint of the epoch of its target.
    (source : ∀ vote ∈ votes, vote.1.source =
      if vote.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The secret keys of the honest members of each committee do not sum to zero.
    (sum : ∀ vote ∈ votes, ∀ committee,
      getBeaconCommittee state vote.1.slot vote.2 = .ok committee →
        (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    -- The attestations of the block are, in order, the honest attestations of the votes.
    (built : List.Forall₂ (fun vote attestation =>
      honestAttestation config state honest key vote.1 vote.2 = .ok attestation)
        votes block.body.attestations.data.toList) :
    -- The block steps pass with the BLS checks.
    ∃ after, processBlock config .bls engine state block = .ok after ∧
      -- If the state holds the target root of a vote for its first slot, the flags below hold.
      ∀ vote ∈ votes, getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        -- Each honest member of the committee of the vote holds the target flag of that epoch.
        ∀ committee, getBeaconCommittee state vote.1.slot vote.2 = .ok committee →
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat := by
  -- From Gloas the proposer builds its own payload, and the block carries no parent request.
  --
  -- Only a full parent can fail the withdrawals, since an empty one skips them.
  --
  -- A proved lemma gives the withdrawals under conditions on the state, some of them assumptions.
  --
  -- A vote at its own slot cannot see its payload, which is why its index is 0.
  --
  -- Attesters with no earlier flag in the epoch add their effective balances to a payment.
  --
  -- The payload vote reads the root of the slot before the vote, hence two epochs of roots.
  --
  -- The body needs a lawful encoding and its counts sized to have a root.
  --
  -- One increment at most the largest effective balance keeps the sync reward in 64 bits.
  obtain ⟨proposer, found, pubkey⟩ := registered block.proposerIndex (Finset.mem_insert_self _ _)
  have lengths : block.body.attestations.data.toList.length = votes.length :=
    built.length_eq.symm
  -- From PQ no honest attestation is aggregated, so there is no vote and no attestation.
  have emptyPq : .pq ≤ fork →
      votes = [] ∧ block.body.attestations.data.toList = [] := fun pq => by
    generalize block.body.attestations.data.toList = attestations at built
    cases built with
    | nil => exact ⟨rfl, rfl⟩
    | cons head _ =>
      have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
      simp [honestAttestation, izar, throw, throwThe, MonadExceptOf.throw] at head
  -- So the block carries no signature to count.
  have signedPq : .pq ≤ fork → getAttestationSignatureCount block.body ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := fun pq => by
    have none := (emptyPq pq).2
    rw [Array.toList_eq_nil_iff] at none
    simp [getAttestationSignatureCount, getAttesterSlashingSignatureCount, none,
      honestBlock.attesterSlashings]
  obtain ⟨after, attested, marked, processed, carried⟩ := processBlock_honestBlock_of_attested
    altair apart honestBlock ⟨proposer, found, pubkey, unslashed _ found⟩ fresh inTree
    votesRoom periodFits proven registryRoom pendingRoom scores sized executes withdraws syncKeys
    roots slotRoom increment scaled incrementLe holds participation storedBound
    (fun _ => by rw [lengths]; exact room)
    (fun preElectra before => by rw [lengths]; exact depositRoom preElectra before)
    signedPq
    (fun attested => ∀ vote ∈ votes,
      getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        ∀ committee, getBeaconCommittee state vote.1.slot vote.2 = .ok committee →
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation attested altair
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat)
    -- The steps before the operations keep every value that the attestations read.
    fun input kept proposerI => by
      have holdsI := kept.budget _ _ holds
      have slotI := kept.slot
      have validatorsI := kept.validators
      have currentI : getCurrentEpoch input = getCurrentEpoch state := by
        unfold getCurrentEpoch
        rw [slotI]
      have previousI : getPreviousEpoch input = getPreviousEpoch state := by
        unfold getPreviousEpoch
        rw [currentI]
      -- The registry holds the proposer, so it is not empty.
      have proposerInside : block.proposerIndex.toNat < state.validators.data.size := by
        unfold getValidator at found
        split at found
        · rename_i located
          exact (Array.getElem?_eq_some_iff.mp located).1
        · cases found
      -- Each vote is for a slot of the previous or the current epoch.
      have bounds : ∀ vote ∈ votes,
          getPreviousEpoch state ≤ computeEpochAtSlot preset vote.1.slot ∧
            computeEpochAtSlot preset vote.1.slot ≤ getCurrentEpoch state := by
        intro vote member
        rw [← slotEpoch vote member]
        have := getPreviousEpoch_le state
        rcases recent vote member with same | same <;> rw [same]
        · exact ⟨UInt64.le_refl _, this⟩
        · exact ⟨this, UInt64.le_refl _⟩
      -- The committees of each vote are the same on both states.
      have committeesI : ∀ vote ∈ votes, ∀ index,
          getBeaconCommittee input vote.1.slot index = getBeaconCommittee state vote.1.slot index :=
        fun vote member index =>
          kept.committees _ (bounds vote member).1 (bounds vote member).2 _ index rfl
      -- The honest attestations built on the state are those built on the input state.
      have builtI : List.Forall₂ (fun vote attestation =>
          honestAttestation config input honest key vote.1 vote.2 = .ok attestation)
            votes block.body.attestations.data.toList :=
        forall₂_imp_of_mem built fun vote _ member made => by
          rw [honestAttestation_eq_of_kept kept (bounds vote member).1 (bounds vote member).2]
          exact made
      have participationI : ParticipationMatches input := fun altair => by
        rw [kept.previousParticipation, kept.currentParticipation, validatorsI]
        exact participation altair
      -- The attestation steps accept them on the input state, which reads the same values.
      obtain ⟨attested, attestedOk, flagged⟩ : ∃ after,
          block.body.attestations.data.toList.foldlM
            (processAttestation config .bls · state.latestBlockHeader.slot ·) input = .ok after ∧
          ∀ vote ∈ votes, getBlockRoot input vote.1.target.epoch = .ok vote.1.target.root →
            ∀ committee, getBeaconCommittee input vote.1.slot vote.2 = .ok committee →
              ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
                (vote.1.target.epoch == getCurrentEpoch input)) index.toNat := by
        by_cases izar : Fork.izar ≤ fork
        -- From Izar no honest attestation is built, so the steps take none.
        · have empty : votes = [] ∧ block.body.attestations.data.toList = [] := by
            generalize block.body.attestations.data.toList = attestations at built
            cases built with
            | nil => exact ⟨rfl, rfl⟩
            | cons head _ =>
              simp [honestAttestation, izar, throw, throwThe, MonadExceptOf.throw] at head
          rw [empty.2]
          exact ⟨input, rfl, fun vote member => by simp [empty.1] at member⟩
        exact foldlM_processAttestation_honestAttestation
          (state := input) altair (honest := honest) (key := key)
          state.latestBlockHeader.slot roots gloasRoots (by rw [slotI]; exact slotRoom) increment
          scaled holdsI (fun later => absurd later izar) participationI
          (paymentRoom_of_kept kept paymentRoom) (by rw [validatorsI]; exact room)
          (fun vote member => by rw [previousI, currentI]; exact recent vote member) slotEpoch
          (fun vote member => by rw [slotI]; exact past vote member)
          (fun vote member => by rw [slotI]; exact early vote member)
          (fun vote member => by rw [slotI]; exact deadline vote member)
          (fun vote member => by
            rw [isAttestationSameSlot_congr kept.slot kept.blockRoots]
            exact indexed vote member)
          (fun vote member => by
            -- A vote exists only before PQ, where the count reads only the registry.
            have pq : ¬.pq ≤ fork := fun pq => by simp [(emptyPq pq).1] at member
            have count := below vote member
            unfold getCommitteeCountPerSlot getActiveValidatorIndices at count ⊢
            simp only [pq, ↓reduceDIte] at count ⊢
            rw [validatorsI]
            exact count)
          (fun vote member => by
            rw [currentI, kept.currentJustified, kept.previousJustified]
            exact source vote member)
          (fun index member => by
            unfold getValidator
            rw [validatorsI]
            exact registered index (Finset.mem_insert_of_mem member))
          (fun vote member committee => by
            rw [committeesI vote member]
            exact sum vote member committee)
          ⟨block.proposerIndex, proposerI, by rw [validatorsI]; exact proposerInside⟩ builtI
      refine ⟨attested, attestedOk, fun vote member rooted committee committeeOk index inside
        honestIndex => ?_, fun pq => ?_, fun pq => ?_⟩
      have flag := flagged vote member
        (by simp only [getBlockRoot, getBlockRootAtSlot_congr slotI kept.blockRoots]; exact rooted)
        committee (by rw [committeesI vote member]; exact committeeOk) index inside honestIndex
      rw [currentI] at flag
      exact flag
      -- From PQ there is no attestation, so the steps leave the input and spend nothing.
      have none := (emptyPq pq).2
      simp only [none, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at attestedOk
      subst attestedOk
      exact ⟨0, by simpa using holdsI, participationI⟩
      -- From PQ there is no attestation, so no orbit signature.
      have none := (emptyPq pq).2
      rw [Array.toList_eq_nil_iff] at none
      exact ⟨0, by simp [getOrbitAttestationSignatureCount, none, pure, Except.pure],
        Nat.zero_le _⟩
  -- The deposit steps accept the deposits, and keep the flags that the attestations set.
  exact ⟨after, processed, fun vote member rooted committee committeeOk index inside honestIndex =>
    carried _ _ (marked vote member rooted committee committeeOk index inside honestIndex)⟩

/-- From Electra, the steps of an honest block with honest slot aggregates pass. -/
theorem processBlock_honestBlock_honestSlotAggregate
    -- The encoding of a block body is lawful.
    [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee is not empty, and `budget` and `scoreBound` are two bounds.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound : Nat}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The state at the slot, an honest set, a secret key per validator index and the block.
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {block : BeaconBlock preset fork}
    -- The engine `engine`.
    {engine : ExecutionEngine preset fork}
    -- The block is that of the proposer of the slot, built with its secret key on the state.
    (honestBlock : HonestBlock config state (key block.proposerIndex) block)
    -- The proposer and each honest validator are registered, before Izar with their public keys.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- Before Izar, the public key of `validator` is that of the secret key of that index.
        (fork < .izar → validator.pubkey = Signatures.skToPk (key index)))
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- From Izar the slot is below 2 ^ `VRF_TREE_DEPTH`, so the tree of the proposer has its leaf.
    (inTree : .izar ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- Before Heze the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The voting period on the deposit contract fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Before Heze each deposit has a Merkle proof, an input, to the deposit root at its index.
    (proven : ∀ (before : fork < .hegota) (position : Nat)
      (inside : position < (block.body.deposits before).data.size), ∃ leaf,
        hashTreeRoot (block.body.deposits before).data[position].data = .ok leaf ∧
        isValidMerkleBranch leaf (block.body.deposits before).data[position].proof.toList
          (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
          ((state.eth1DepositIndex before).toNat + position)
          (state.eth1Data before).depositRoot = true)
    -- Before Heze the registry has room for each deposit.
    (registryRoom : ∀ before : fork < .hegota, state.validators.data.size +
      (block.body.deposits before).data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- Before Heze the pending deposits have room for each deposit.
    (pendingRoom : ∀ before : fork < .hegota,
      (state.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
        preset.PENDING_DEPOSITS_LIMIT.toNat)
    -- From Altair the inactivity scores hold one entry for each validator.
    (scores : InactivityScoresMatch state)
    -- From Gloas each count of the body fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas the execution part of the block passes after its header, an assumption.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config .bls engine headed block.body bellatrix = .ok executed)
    -- From Gloas the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config .bls state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (syncKeys : ∀ (during : .altair ≤ fork ∧ fork < .izar),
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The buffer of block roots reaches the first slot of the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots holds two epochs.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- One increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Izar each stored maximum is at most the largest one that a request can set.
    (storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- From Gloas each pending payment of the builders plus the budget fits in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    -- The data list `datas`.
    {datas : List AttestationData}
    -- The budget, a share per aggregate and 64 reward bounds per validator fit in 64 bits.
    (room : budget + datas.length * (state.validators.data.size *
      (64 * preset.baseRewardCeilingAt fork) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) < 2 ^ 64)
    -- The target epoch of each data is the previous or the current epoch.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch of each data is the epoch of its slot.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Each data is of a slot before the slot of the state.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of each data.
    (early : ∀ data ∈ datas,
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- The index of each data follows the rule of its fork.
    (indexed : ∀ data ∈ datas, if .glamsterdam ≤ fork then
        -- From Gloas the index is below 2.
        data.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state data = .ok true → data.index = 0)
        -- Before Gloas the index is 0.
      else data.index = 0)
    -- The active validators times the committees of each epoch fit in 64 bits.
    (shuffleRoom : ∀ data ∈ datas, (getActiveValidatorIndices state data.target.epoch).length *
      ((getCommitteeCountPerSlot state data.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The source of each data is the justified checkpoint of the epoch of its target.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The secret keys of the honest members of the committees of each slot do not sum to zero.
    (sum : ∀ data ∈ datas, ∀ committees, (List.range
        (getCommitteeCountPerSlot state data.target.epoch).toNat).mapM
      (fun position => getBeaconCommittee state data.slot position.toUInt64) = .ok committees →
        (((committees.flatMap (honestSigners honest)).map key).map (·.val)).sum ≠ 0)
    -- The attestations of the block are, in order, the honest aggregates of the data.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate electra config state honest key data = .ok attestation)
        datas block.body.attestations.data.toList) :
    -- The block steps pass with the BLS checks.
    ∃ after, processBlock config .bls engine state block = .ok after ∧
      -- If the state holds the target root of a data for its first slot, the flags below hold.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Take a committee of the slot of the data, at an index below the count per slot.
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot state data.target.epoch →
          getBeaconCommittee state data.slot committeeIndex = .ok committee →
            -- Each honest member of that committee then holds the timely target flag.
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
              (Nat.le_trans (by decide) electra) (data.target.epoch == getCurrentEpoch state))
                index.toNat := by
  -- From Gloas the proposer builds its own payload, and the block carries no parent request.
  --
  -- Only a full parent can fail the withdrawals, since an empty one skips them.
  --
  -- A proved lemma gives the withdrawals under conditions on the state, some of them assumptions.
  --
  -- A vote at its own slot cannot see its payload, which is why its index is 0.
  --
  -- Attesters with no earlier flag in the epoch add their effective balances to a payment.
  --
  -- The payload vote reads the root of the slot before the vote, hence two epochs of roots.
  --
  -- The body needs a lawful encoding and its counts sized to have a root.
  --
  -- One increment at most the largest effective balance keeps the sync reward in 64 bits.
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨proposer, found, pubkey⟩ := registered block.proposerIndex (Finset.mem_insert_self _ _)
  have lengths : block.body.attestations.data.toList.length = datas.length :=
    built.length_eq.symm
  -- From PQ no honest aggregate is built, so there is no data and no attestation.
  have emptyPq : .pq ≤ fork →
      datas = [] ∧ block.body.attestations.data.toList = [] := fun pq => by
    generalize block.body.attestations.data.toList = attestations at built
    cases built with
    | nil => exact ⟨rfl, rfl⟩
    | cons head _ =>
      have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
      simp [honestSlotAggregate, izar, throw, throwThe, MonadExceptOf.throw] at head
  have noPq : ∀ data ∈ datas, ¬.pq ≤ fork := fun data member pq => by
    simp [(emptyPq pq).1] at member
  -- So the block carries no signature to count.
  have signedPq : .pq ≤ fork → getAttestationSignatureCount block.body ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := fun pq => by
    have none := (emptyPq pq).2
    rw [Array.toList_eq_nil_iff] at none
    simp [getAttestationSignatureCount, getAttesterSlashingSignatureCount, none,
      honestBlock.attesterSlashings]
  obtain ⟨after, attested, marked, processed, carried⟩ := processBlock_honestBlock_of_attested
    altair apart honestBlock ⟨proposer, found, pubkey, unslashed _ found⟩ fresh inTree
    votesRoom periodFits proven registryRoom (fun _ before => pendingRoom before) scores
    sized executes withdraws syncKeys roots slotRoom increment scaled incrementLe holds
    participation storedBound (fun _ => by rw [lengths]; exact room)
    (fun preElectra => absurd electra (Nat.not_le_of_lt preElectra))
    signedPq
    (fun attested => ∀ data ∈ datas,
      getBlockRoot state data.target.epoch = .ok data.target.root →
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot state data.target.epoch →
          getBeaconCommittee state data.slot committeeIndex = .ok committee →
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation attested
              altair (data.target.epoch == getCurrentEpoch state)) index.toNat)
    fun input kept proposerI => by
      have holdsI := kept.budget _ _ holds
      have slotI := kept.slot
      have validatorsI := kept.validators
      have currentI : getCurrentEpoch input = getCurrentEpoch state := by
        unfold getCurrentEpoch
        rw [slotI]
      have previousI : getPreviousEpoch input = getPreviousEpoch state := by
        unfold getPreviousEpoch
        rw [currentI]
      -- The registry holds the proposer, so it is not empty.
      have proposerInside : block.proposerIndex.toNat < state.validators.data.size := by
        unfold getValidator at found
        split at found
        · rename_i located
          exact (Array.getElem?_eq_some_iff.mp located).1
        · cases found
      -- Each aggregate is for a slot of the previous or the current epoch.
      have bounds : ∀ data ∈ datas,
          getPreviousEpoch state ≤ computeEpochAtSlot preset data.slot ∧
            computeEpochAtSlot preset data.slot ≤ getCurrentEpoch state := by
        intro data member
        rw [← slotEpoch data member]
        have := getPreviousEpoch_le state
        rcases recent data member with same | same <;> rw [same]
        · exact ⟨UInt64.le_refl _, this⟩
        · exact ⟨this, UInt64.le_refl _⟩
      -- The committees of each slot, and their count, are the same on both states.
      have committeesI : ∀ data ∈ datas, ∀ index,
          getBeaconCommittee input data.slot index = getBeaconCommittee state data.slot index :=
        fun data member index =>
          kept.committees _ (bounds data member).1 (bounds data member).2 _ index rfl
      -- Before PQ, which each data implies, the active indices read only the registry.
      have activeI : ¬.pq ≤ fork → ∀ epoch,
          getActiveValidatorIndices input epoch = getActiveValidatorIndices state epoch := by
        intro pq epoch
        unfold getActiveValidatorIndices
        simp only [pq, ↓reduceDIte]
        rw [validatorsI]
      have countI : ¬.pq ≤ fork → ∀ epoch,
          getCommitteeCountPerSlot input epoch = getCommitteeCountPerSlot state epoch := by
        intro pq epoch
        unfold getCommitteeCountPerSlot
        rw [activeI pq]
      -- The honest aggregates built on the state are those built on the input state.
      have builtI : List.Forall₂ (fun data attestation =>
          honestSlotAggregate electra config input honest key data = .ok attestation)
            datas block.body.attestations.data.toList :=
        forall₂_imp_of_mem built fun data _ member made => by
          rw [honestSlotAggregate_eq_of_kept electra kept (bounds data member).1
            (bounds data member).2]
          exact made
      have participationI : ParticipationMatches input := fun altair => by
        rw [kept.previousParticipation, kept.currentParticipation, validatorsI]
        exact participation altair
      -- The attestation steps accept them on the input state, which reads the same values.
      obtain ⟨attested, attestedOk, flagged⟩ : ∃ after,
          block.body.attestations.data.toList.foldlM
            (processAttestation config .bls · state.latestBlockHeader.slot ·) input = .ok after ∧
          ∀ data ∈ datas, getBlockRoot input data.target.epoch = .ok data.target.root →
            ∀ committeeIndex committee,
              committeeIndex < getCommitteeCountPerSlot input data.target.epoch →
              getBeaconCommittee input data.slot committeeIndex = .ok committee →
                ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
                  (Nat.le_trans (by decide) electra) (data.target.epoch == getCurrentEpoch input))
                    index.toNat := by
        by_cases izar : Fork.izar ≤ fork
        -- From Izar no honest aggregate is built, so the steps take none.
        · have empty : datas = [] ∧ block.body.attestations.data.toList = [] := by
            generalize block.body.attestations.data.toList = attestations at built
            cases built with
            | nil => exact ⟨rfl, rfl⟩
            | cons head _ =>
              simp [honestSlotAggregate, izar, throw, throwThe, MonadExceptOf.throw] at head
          rw [empty.2]
          exact ⟨input, rfl, fun data member => by simp [empty.1] at member⟩
        exact foldlM_processAttestation_honestSlotAggregate
          (state := input) electra (honest := honest) (key := key)
          state.latestBlockHeader.slot roots gloasRoots (by rw [slotI]; exact slotRoom) increment
          scaled holdsI (fun later => absurd later izar) participationI
          (paymentRoom_of_kept kept paymentRoom) (by rw [validatorsI]; exact room)
          (fun data member => by rw [previousI, currentI]; exact recent data member) slotEpoch
          (fun data member => by rw [slotI]; exact past data member)
          (fun data member => by rw [slotI]; exact early data member)
          (fun data member => by
            rw [isAttestationSameSlot_congr kept.slot kept.blockRoots]
            exact indexed data member)
          (fun data member => by
            rw [activeI (noPq data member), countI (noPq data member)]
            exact shuffleRoom data member)
          (fun data member => by
            rw [currentI, kept.currentJustified, kept.previousJustified]
            exact source data member)
          (fun index member => by
            unfold getValidator
            rw [validatorsI]
            exact registered index (Finset.mem_insert_of_mem member))
          (fun data member committees committeesOk => by
            rw [countI (noPq data member)] at committeesOk
            simp only [committeesI data member] at committeesOk
            exact sum data member committees committeesOk)
          ⟨block.proposerIndex, proposerI, by rw [validatorsI]; exact proposerInside⟩ builtI
      refine ⟨attested, attestedOk, fun data member rooted committeeIndex committee below
        committeeOk index inside honestIndex => ?_, fun pq => ?_, fun pq => ?_⟩
      have flag := flagged data member
        (by simp only [getBlockRoot, getBlockRootAtSlot_congr slotI kept.blockRoots]; exact rooted)
        committeeIndex committee (by rw [countI (noPq data member)]; exact below)
        (by rw [committeesI data member]; exact committeeOk) index inside honestIndex
      rw [currentI] at flag
      exact flag
      -- From PQ there is no attestation, so the steps leave the input and spend nothing.
      have none := (emptyPq pq).2
      simp only [none, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at attestedOk
      subst attestedOk
      exact ⟨0, by simpa using holdsI, participationI⟩
      -- From PQ there is no attestation, so no orbit signature.
      have none := (emptyPq pq).2
      rw [Array.toList_eq_nil_iff] at none
      exact ⟨0, by simp [getOrbitAttestationSignatureCount, none, pure, Except.pure],
        Nat.zero_le _⟩
  exact ⟨after, processed, fun data member rooted committeeIndex committee below committeeOk index
    inside honestIndex => carried _ _
      (marked data member rooted committeeIndex committee below committeeOk index inside
        honestIndex)⟩

/-- From PQ, the steps of an honest block that carries the collector's groups pass.

The collector reads the state at the slot, before the block.

The data of each group is that of a recent slot before the block, with the source of its epoch.

Its index, the payload vote, is below 2, and 0 on a block of its own slot.

The base reward curve has room, and the preset has a committee position per slot.

Its signature cap is within the attesters of one slot.

The other conditions are those of `processBlock_honestBlock_honestSlotAggregate` that bind at PQ.

The attesting sets are well formed, and those of the previous and the current epoch are held.

Both held sets meet `OrbitScaleFitAt` for `scale`.

`B * 2^26` fits for `B = baseRewardCeilingAt .pq`.

Each attester then earns at most `B * max 1 scale`.

The budget must leave room for the shares of the actual signers `S` of the groups.

The room is `S * 64 * (B * max 1 scale) / 448`, plus the undivided `S * 64 * (B * max 1 scale)`.

Each member of each group then holds the timely target flag of its target epoch.

That needs the state to hold the target root for the first slot of the target epoch. -/
theorem processBlock_honestBlock_collected [LawfulSszType (BeaconBlockBody preset .pq)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound scale : Nat}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {state : BeaconState preset .pq} {proposerKey : Signatures.SecretKey}
    {block : BeaconBlock preset .pq} {engine : ExecutionEngine preset .pq}
    (honestBlock : HonestBlock config state proposerKey block)
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false)
    (fresh : state.latestBlockHeader.slot < state.slot)
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (scores : InactivityScoresMatch state)
    (sized : SszType.Sized block.body)
    (withdraws : ∀ parented headed : BeaconState preset .pq,
      processParentExecutionPayload config .bls state (by decide) block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (by decide) (fun before => absurd before (by decide)) =
          .ok withdrawn)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (holds : WithinBudget budget scoreBound state)
    (participation : ParticipationMatches state)
    (storedBound : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments (by decide)).elements.toList,
      payment.weight.toNat + budget < 2 ^ 64)
    (pqRoom : BaseRewardRoom state)
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (signatureBudget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    {singles : List SingleAttestationPq}
    {groups : List (AttestationData × List SingleAttestationPq)}
    -- An honest block carries no attester slashing, so the collector takes none.
    (collected :
      CollectedGroups config .bls state singles [] groups block.body.attestations.data)
    (sets : AttestingSetsWellFormed state) (held : AttestingSetHeld state (getCurrentEpoch state))
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    (fitPrevious : OrbitScaleFitAt state (by decide) (getPreviousEpoch state) scale)
    (fitCurrent : OrbitScaleFitAt state (by decide) (getCurrentEpoch state) scale)
    (wide : preset.baseRewardCeilingAt .pq * 2 ^ 26 < 2 ^ 64)
    (room : budget + (groups.map (·.2.length)).sum *
      (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
        (groups.map (·.2.length)).sum * (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) <
          2 ^ 64)
    (recent : ∀ g ∈ groups, g.1.target.epoch = getPreviousEpoch state ∨
      g.1.target.epoch = getCurrentEpoch state)
    (slotEpoch : ∀ g ∈ groups, g.1.target.epoch = computeEpochAtSlot preset g.1.slot)
    (past : ∀ g ∈ groups, g.1.slot.toNat < state.slot.toNat)
    (early : ∀ g ∈ groups,
      g.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (source : ∀ g ∈ groups, g.1.source =
      if g.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    (indexed : ∀ g ∈ groups,
      g.1.index < 2 ∧ (isAttestationSameSlot state g.1 = .ok true → g.1.index = 0)) :
    ∃ after, processBlock config .bls engine state block = .ok after ∧
      ∀ g ∈ groups, getBlockRoot state g.1.target.epoch = .ok g.1.target.root →
        ∀ m ∈ g.2, TargetFlagAt (recentParticipation after (by decide)
          (g.1.target.epoch == getCurrentEpoch state)) m.attesterIndex.toNat := by
  obtain ⟨proposer, found, unslashed⟩ := owned
  -- The block carries no attester slashing, so it counts only the bits of the groups.
  have signedPq : getAttestationSignatureCount block.body ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
    have folded : ∀ (l : List (Attestation preset .pq)) n,
        l.foldl (fun n a => n + a.aggregationBits.bits.count true) n =
          n + (l.map (·.aggregationBits.bits.count true)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => intro n; simp [ih, Nat.add_assoc]
    unfold getAttestationSignatureCount getAttesterSlashingSignatureCount
    rw [honestBlock.attesterSlashings, ← Array.foldl_toList, folded]
    simpa using CollectedGroups.signers_le collected
  obtain ⟨after, attested, marked, processed, carried⟩ := processBlock_honestBlock_of_attested
    (by decide) apart honestBlock
    ⟨proposer, found, fun before => absurd before (by decide), unslashed⟩ fresh (fun _ => inTree)
    (fun before => absurd before (by decide)) periodFits
    (fun before => absurd before (by decide)) (fun before => absurd before (by decide))
    (fun _ before => absurd before (by decide)) scores (fun _ => sized)
    (fun before => absurd before (by decide)) (fun _ => withdraws) (fun during => absurd during.2
      (by decide)) roots slotRoom increment scaled incrementLe holds participation
    (fun _ => storedBound)
    (fun before => absurd before (by decide)) (fun before => absurd before (by decide))
    (fun _ => signedPq)
    (fun attested => ∀ g ∈ groups, getBlockRoot state g.1.target.epoch = .ok g.1.target.root →
      ∀ m ∈ g.2, TargetFlagAt (recentParticipation attested (by decide)
        (g.1.target.epoch == getCurrentEpoch state)) m.attesterIndex.toNat)
    fun input kept proposerI => by
      have holdsI := kept.budget _ _ holds
      have slotI := kept.slot
      have validatorsI := kept.validators
      have currentI : getCurrentEpoch input = getCurrentEpoch state := by
        unfold getCurrentEpoch
        rw [slotI]
      have previousI : getPreviousEpoch input = getPreviousEpoch state := by
        unfold getPreviousEpoch
        rw [currentI]
      have proposerInside : block.proposerIndex.toNat < state.validators.data.size := by
        unfold getValidator at found
        split at found
        · rename_i located
          exact (Array.getElem?_eq_some_iff.mp located).1
        · cases found
      -- From PQ the active indices are the members of the attesting sets, which are kept.
      have setsEq : ∀ (pq : Fork.pq ≤ Fork.pq) epoch,
          getAttestingSet input pq epoch = getAttestingSet state pq epoch :=
        kept.sets.getAttestingSet_eq
      -- The data of each group is of the previous or the current epoch.
      have bounds : ∀ g ∈ groups,
          getPreviousEpoch state ≤ computeEpochAtSlot preset g.1.slot ∧
            computeEpochAtSlot preset g.1.slot ≤ getCurrentEpoch state := by
        intro g member
        rw [← slotEpoch g member]
        have := getPreviousEpoch_le state
        rcases recent g member with same | same <;> rw [same]
        · exact ⟨UInt64.le_refl _, this⟩
        · exact ⟨this, UInt64.le_refl _⟩
      -- So the collector reads the same values on the input state.
      have readsI : ∀ g ∈ groups,
          AttesterReadsKept config (computeEpochAtSlot preset g.1.slot) state input :=
        fun g member =>
          { committees := fun slot index same =>
              kept.committees _ (bounds g member).1 (bounds g member).2 slot index same
            count := by
              simp only [getCommitteeCountPerSlotChecked, getActiveValidatorIndicesChecked,
                setsEq, validatorsI]
            domain := fun _ => by
              simp only [getDomain, kept.forkVersions, kept.genesisValidatorsRoot, Option.getD_some]
            keys := by unfold XmssKeysKept validatorKeyFields; rw [kept.validators]
            includable := singleDataIncludable_congr kept.slot kept.blockRoots
              kept.currentJustified kept.previousJustified }
      have collectedI : CollectedGroups config .bls input singles [] groups
          block.body.attestations.data :=
        ⟨collected.1, collected.2.1, forall₂_imp_of_mem collected.2.2.1
          fun g _ member group => group.transport (readsI g member), by
          -- The orbit reads of the input state are those of the state, since its sets are kept.
          have orbitI : isOrbitSingle input = isOrbitSingle state := by
            funext m
            simp only [isOrbitSingle, collectOrbit, setsEq]
          rw [orbitI]
          exact collected.2.2.2⟩
      have pqRoomI : BaseRewardRoom input := by
        unfold BaseRewardRoom stakeEffectiveSum
        rw [currentI, validatorsI]
        exact pqRoom
      have participationI : ParticipationMatches input := fun altair => by
        rw [kept.previousParticipation, kept.currentParticipation, validatorsI]
        exact participation altair
      -- The attesting sets are kept, so their facts carry over to the input state.
      have inRangeI : AttestingSetsInRange input := fun pq epoch set read => by
        rw [validatorsI]
        exact sets.inRange pq epoch set (by rwa [setsEq] at read)
      have setsActiveI : AttestingSetsActive input := fun pq epoch set read => by
        rw [validatorsI]
        exact sets.active pq epoch set (by rwa [setsEq] at read)
      have heldI : AttestingSetHeld input (getCurrentEpoch input) := fun pq => by
        rw [currentI, setsEq]
        exact held pq
      have previousHeldI : AttestingSetHeld input (getPreviousEpoch input) := fun pq => by
        rw [previousI, setsEq]
        exact previousHeld pq
      have fitPreviousI : OrbitScaleFitAt input (by decide) (getPreviousEpoch input) scale :=
        fun set read => by
          rw [previousI, setsEq] at read
          exact fitPrevious set read
      have fitCurrentI : OrbitScaleFitAt input (by decide) (getCurrentEpoch input) scale :=
        fun set read => by
          rw [currentI, setsEq] at read
          exact fitCurrent set read
      obtain ⟨attested, attestedOk, budgetA, flagged⟩ := foldlM_processAttestation_collected
        (state := input) state.latestBlockHeader.slot roots gloasRoots
        (by rw [slotI]; exact slotRoom) increment scaled positions signatureBudget holdsI
        (by rw [validatorsI]; exact storedBound) inRangeI heldI setsActiveI previousHeldI
        fitPreviousI fitCurrentI wide
        participationI (paymentRoom_of_kept kept (fun _ => paymentRoom) (by decide)) pqRoomI
        collectedI room
        (fun g member => by rw [previousI, currentI]; exact recent g member) slotEpoch
        (fun g member => by rw [slotI]; exact past g member)
        (fun g member => by rw [slotI]; exact early g member)
        (fun g member => by
          rw [currentI, kept.currentJustified, kept.previousJustified]
          exact source g member)
        (fun g member => by
          rw [isAttestationSameSlot_congr kept.slot kept.blockRoots]
          exact indexed g member)
        ⟨block.proposerIndex, proposerI, by rw [validatorsI]; exact proposerInside⟩
      obtain ⟨spent, -, holdsA, participationA⟩ := budgetA
      -- The attestation steps keep what the orbit count reads, so it is that of the input state.
      obtain ⟨count, counted, capped⟩ := CollectedGroups.orbitSignatureCount_le (body := block.body)
        collectedI holdsI.within positions signatureBudget
        (fun g member => by
          rcases recent g member with same | same <;> rw [same]
          · rw [← previousI]; exact previousHeldI (by decide)
          · rw [← currentI]; exact heldI (by decide))
        slotEpoch (fun g member => (indexed g member).1)
      obtain ⟨balances, previous, current, payments, shaped⟩ :=
        foldlM_processAttestation_shape (by decide) attestedOk
      -- So each attestation has the same attesters in both states.
      have sameSets : ∀ (pq : Fork.pq ≤ .pq) (epoch : Epoch),
          getAttestingSet attested pq epoch = getAttestingSet input pq epoch := fun _ _ => by
        rw [shaped]; rfl
      have sameAttesters : ∀ attestation,
          getAttestingIndices attested attestation = getAttestingIndices input attestation :=
        fun attestation => getAttestingIndices_eq_of_eq (by rw [shaped]) (by rw [shaped])
          attestation fun pq => sameSets pq _
      refine ⟨attested, attestedOk, fun g member rooted m mIn => ?_,
        fun _ => ⟨spent, holdsA, participationA⟩,
        fun _ => ⟨count, by
          unfold getOrbitAttestationSignatureCount at counted ⊢
          simp only [sameSets, sameAttesters]
          exact counted, capped⟩⟩
      have flag := flagged g member
        (by simp only [getBlockRoot, getBlockRootAtSlot_congr slotI kept.blockRoots]; exact rooted)
        m mIn
      rw [currentI] at flag
      exact flag
  exact ⟨after, processed, fun g member rooted m mIn => carried _ _ (marked g member rooted m mIn)⟩

/-- Before Izar, a block that passes its steps at its state's slot passes with both checks.

From Izar the proposer signs its block with leanXMSS instead.

See `applySignedBlock_of_processBlock_pq`. -/
theorem applySignedBlock_of_processBlock
    -- The encoding of a beacon state is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The state `state`, state `after` and secret key `key`.
    {state after : BeaconState preset fork} {key : Signatures.SecretKey}
    -- The block `block` and engine `engine`.
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    -- The fork is before Izar, where the proposer signs with BLS.
    (before : fork < .izar)
    -- The block is at the slot of the state.
    (slot : block.slot = state.slot)
    -- The registry holds the proposer as a validator `validator`.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      -- The public key of `validator` is that of the secret key `key`.
      validator.pubkey = Signatures.skToPk key)
    -- The block steps with the BLS checks take the state to `after`.
    (processed : processBlock config .bls engine state block = .ok after)
    -- From Gloas each count of the state after fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → Sized after) :
    -- The state after has a root.
    ∃ root signature, hashTreeRoot after = .ok root ∧
      -- The proposer signs the block with that state root.
      getBlockSignature config state { block with stateRoot := root } key = .ok signature ∧
      -- The signed block passes the step of a run with its signature and state root checked.
      applySignedBlock config .bls engine state
          { message := { block with stateRoot := root }
            signature := fun _ => signature
            xmssSignature := fun pq => absurd pq (Nat.not_le_of_lt before) } true = .ok after := by
  obtain ⟨validator, found, pubkey⟩ := owned
  -- The header step computes the root of the body of the block.
  obtain ⟨run, -⟩ := processBlock_ok processed
  obtain ⟨bodyRoot, bodied, -⟩ := processBlockHeader_eq run.input.headedOk
  -- Before Gloas the preset bounds every count of the state.
  have afterSized : Sized after :=
    if before : fork < .glamsterdam then BeaconState.sized_of_lt before after
    else sized (Nat.le_of_not_lt before)
  obtain ⟨root, rooted⟩ := hashTreeRoot_total afterSized
  -- The block has the root of its header, so its signing root has a value.
  obtain ⟨headerRoot, headerRooted⟩ := hashTreeRoot_total (AlwaysSized.sized
    (BeaconBlockHeader.mk block.slot block.proposerIndex block.parentRoot root bodyRoot))
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_BEACON_PROPOSER
    (some (computeEpochAtSlot preset block.slot))
  obtain ⟨signingRoot, signingRooted⟩ :=
    hashTreeRoot_total (sized_of_countsBounded (by decide) (SigningData.mk headerRoot domain))
  have signingOk : computeSigningRoot { block with stateRoot := root } domain =
      .ok signingRoot := by
    unfold computeSigningRoot
    rw [← BeaconBlock.hashTreeRoot_header (block := { block with stateRoot := root }) bodied,
      headerRooted]
    exact signingRooted
  obtain ⟨signature, made⟩ := Signatures.sign_ok key (bytesOfVector signingRoot)
  have signatureOk : getBlockSignature config state { block with stateRoot := root } key =
      .ok signature := by
    rw [getBlockSignature, signAtEpoch, domained, mapError_ok_bind, signingOk, mapError_ok_bind,
      made]
    simp only [show ¬Fork.izar ≤ fork from Nat.not_le_of_lt before, ↓reduceIte]
    rfl
  -- The proposer verifies the signature, at the epoch of the state.
  have verified := verifyBlockSignature_of_getBlockSignature
    (signed := ⟨{ block with stateRoot := root }, fun _ => signature,
      fun pq => absurd pq (Nat.not_le_of_lt before)⟩) before found pubkey
    (by rw [slot]; rfl) signatureOk
  -- The block steps never read the state root of the block.
  have same : processBlock config .bls engine state { block with stateRoot := root } =
      processBlock config .bls engine state block := rfl
  refine ⟨root, signature, rooted, signatureOk, ?_⟩
  -- The signature verifies, the block runs, and the state after it has the root of the block.
  exact applySignedBlock_eq_result
    { signatureOk := fun _ => verified, processed := after, processedOk := same.trans processed,
      rootOk := fun _ => rooted }

/-- The parent payload keeps the number of validators: its requests write records, not new ones. -/
private theorem validators_size_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    after.validators.data.size = state.validators.data.size :=
  processParentExecutionPayload_step_of
    (fun s t => t.validators.data.size = s.validators.data.size) (fun _ => rfl)
    (fun one two => two.trans one) (fun _ same => by rw [same])
    (fun ok => (sameSizes_processWithdrawalRequest ok).1)
    (fun ok => (sameSizes_processConsolidationRequest ok).1) computed

/-- From Gloas, the proposer of a block whose steps pass names a validator of the state.

The header step reads it after the parent payload, which keeps the number of validators. -/
private theorem processBlock_proposer_registered (gloas : .glamsterdam ≤ fork)
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (processed : processBlock config checks engine state block = .ok after) :
    ∃ proposer, getValidator state block.proposerIndex = .ok proposer := by
  obtain ⟨_, _, started, -⟩ := processBlock_operationsInput processed
  obtain ⟨run, -⟩ := started.exists_run
  obtain ⟨-, -, -, -, proposer, found, -⟩ := processBlockHeader_checks run.headedOk
  have size := validators_size_processParentExecutionPayload (run.parentedOk gloas)
  rw [getValidator_eq_ok_iff] at found
  obtain ⟨inside, -⟩ := Array.getElem?_eq_some_iff.mp found
  exact ⟨_, getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem (size ▸ inside))⟩

/-- From Izar, a block at the slot of a state that passes its steps passes them with both checks.

This holds when its proposer signs it with leanXMSS.

The proposer sets its state root to the root of the state after it, then signs it.

That its signature verifies is an assumption about the honest signer, not a proof.

The encoding of a beacon state must be lawful, and the state after the block must be sized. -/
theorem applySignedBlock_of_processBlock_pq [LawfulSszProjection (BeaconState preset fork)]
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} (pq : .izar ≤ fork)
    (processed : processBlock config .bls engine state block = .ok after)
    (sized : Sized after)
    (signs : ∀ root, hashTreeRoot after = .ok root → ∃ signature,
      HonestXmssBlockSignature config state pq { block with stateRoot := root } signature) :
    ∃ root signature, hashTreeRoot after = .ok root ∧
      HonestXmssBlockSignature config state pq { block with stateRoot := root } signature ∧
      applySignedBlock config .bls engine state
        { message := { block with stateRoot := root }
          signature := fun before => absurd pq (Nat.not_le_of_lt before)
          xmssSignature := fun _ => signature } true = .ok after := by
  obtain ⟨root, rooted⟩ := hashTreeRoot_total sized
  obtain ⟨signature, honest⟩ := signs root rooted
  -- The block steps never read the state root of the block.
  have same : processBlock config .bls engine state { block with stateRoot := root } =
      processBlock config .bls engine state block := rfl
  refine ⟨root, signature, rooted, honest, ?_⟩
  -- The signature verifies, the block runs, and the state after it has the root of the block.
  let run : ApplySignedBlockRun config .bls engine state
      { message := { block with stateRoot := root }
        signature := fun before => absurd pq (Nat.not_le_of_lt before)
        xmssSignature := fun _ => signature } true :=
    { signatureOk := fun _ => verifyBlockSignature_of_honestXmss pq
        (processBlock_proposer_registered (Nat.le_trans (by decide) pq) processed) honest,
      processed := after,
      processedOk := same.trans processed, rootOk := fun _ => rooted }
  exact applySignedBlock_eq_result run

end EthLib.Consensus
