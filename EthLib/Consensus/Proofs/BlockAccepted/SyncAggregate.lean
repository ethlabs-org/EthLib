module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
-- The proofs use the private value of the reward, and the index of a key that a validator holds.
import all EthLib.Consensus.Proofs.HonestBlock
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
-- The proofs use the private frame of the sync committees and the proposer lookahead.
import all EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
-- The proofs use the private steps that keep the total active balance.
import all EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock

/-!
# Proofs: the valid sync aggregate of a Gloas or Heze block succeeds

The sync committee signs the root of the block at the slot before.

The conditions on the aggregate and the room for its rewards are on the state before the block.

Only the room of the balances is on the state after the attestations, which pay the proposer.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A sync aggregate that members of the current sync committee signed for the slot before. -/
structure ValidSyncAggregate (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (during : .altair ≤ fork ∧ fork < .izar)
    (aggregate : SyncAggregate preset) : Prop where
  /-- The keys of the members that signed verify the root of the block at that slot. -/
  signed : ∃ pubkeys domain root signingRoot,
    syncParticipantPubkeys (state.currentSyncCommittee during).value
      aggregate.syncCommitteeBits = .ok pubkeys ∧
    getDomain config state DOMAIN_SYNC_COMMITTEE
      (some (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1))) = .ok domain ∧
    getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root ∧
    computeSigningRoot root domain = .ok signingRoot ∧
    syncAggregateVerify checks pubkeys (bytesOfVector signingRoot)
      aggregate.syncCommitteeSignature = true

/-- What the rewards of a sync aggregate need of the state. -/
structure SyncAggregateRoom (budget scoreBound : Nat) (state : BeaconState preset fork)
    (during : .altair ≤ fork ∧ fork < .izar) : Prop where
  /-- The balances are within the budget. -/
  holds : WithinBudget budget scoreBound state
  /-- The increment is positive. -/
  increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0
  /-- Its product with the reward factor fits. -/
  scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
  /-- It is at most the largest effective balance. -/
  incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestCapAt fork
  /-- An epoch has a slot. -/
  slots : preset.SLOTS_PER_EPOCH ≠ 0
  /-- The committee has a member. -/
  members : preset.SYNC_COMMITTEE_SIZE ≠ 0
  /-- The base rewards of the registry fit above the budget. -/
  fits : budget + state.validators.data.size * (64 * preset.baseRewardCeilingAt fork) < 2 ^ 64
  /-- Each key of the committee is that of a validator, as `Run.syncCommittee_keys` proves. -/
  keys : ∀ key ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
    key ∈ validatorKeys state
  /-- The proposer of the slot is a validator of the registry. -/
  proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
    index.toNat < state.validators.data.size

/-- The rewards of the members succeed when each balance has room for all of them. -/
private theorem foldlM_applySyncReward_exists_ok {reward share : Gwei} {proposer : ValidatorIndex} :
    ∀ (members : List (ValidatorIndex × Bool)) (state : BeaconState preset fork),
      proposer.toNat < state.balances.data.size →
      (∀ member ∈ members, member.1.toNat < state.balances.data.size) →
      (∀ balance ∈ state.balances.data,
        balance.toNat + members.length * (reward.toNat + share.toNat) < 2 ^ 64) →
      ∃ after, members.foldlM (applySyncReward reward share (.ok proposer)) state = .ok after
  | [], state, _, _, _ => ⟨state, rfl⟩
  | (index, true) :: members, state, chosen, inside, room => by
    have here : index.toNat < state.balances.data.size := inside _ List.mem_cons_self
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at room
    have own := room _ (Array.getElem_mem here)
    obtain ⟨raised, raisedOk⟩ : ∃ raised, increaseBalance state index reward = .ok raised :=
      ⟨_, increaseBalance_eq_ok_iff.mpr ⟨here, by omega, rfl⟩⟩
    obtain ⟨_, _, raisedEq⟩ := increaseBalance_eq_ok_iff.mp raisedOk
    -- Each balance rises by at most the reward.
    have first : ∀ balance ∈ raised.balances.data, balance.toNat + share.toNat +
        members.length * (reward.toNat + share.toNat) < 2 ^ 64 := by
      intro balance member
      rw [raisedEq] at member
      rcases Array.mem_or_eq_of_mem_set (by simpa [BeaconState.putBalance] using member) with
        old | rfl
      · have := room _ old
        omega
      · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
    have chosen' : proposer.toNat < raised.balances.data.size := by
      rw [(sameSizes_increaseBalance raisedOk).2]
      exact chosen
    have most := first _ (Array.getElem_mem chosen')
    obtain ⟨paid, paidOk⟩ : ∃ paid, increaseBalance raised proposer share = .ok paid :=
      ⟨_, increaseBalance_eq_ok_iff.mpr ⟨chosen', by omega, rfl⟩⟩
    obtain ⟨_, _, paidEq⟩ := increaseBalance_eq_ok_iff.mp paidOk
    have sizes : paid.balances.data.size = state.balances.data.size :=
      (sameSizes_increaseBalance paidOk).2.trans (sameSizes_increaseBalance raisedOk).2
    obtain ⟨after, restOk⟩ := foldlM_applySyncReward_exists_ok
      (reward := reward) (share := share) members paid
      (by rw [sizes]; exact chosen)
      (fun member listed => by rw [sizes]; exact inside member (List.mem_cons_of_mem _ listed))
      (fun balance member => by
        rw [paidEq] at member
        rcases Array.mem_or_eq_of_mem_set (by simpa [BeaconState.putBalance] using member) with
          old | rfl
        · have := first _ old
          omega
        · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega)
    refine ⟨after, ?_⟩
    rw [List.foldlM_cons, applySyncReward_eq_result_of_signed rfl
      ⟨raised, proposer, paid, raisedOk, rfl, paidOk⟩]
    exact restOk
  | (index, false) :: members, state, chosen, inside, room => by
    have here : index.toNat < state.balances.data.size := inside _ List.mem_cons_self
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at room
    obtain ⟨paid, paidOk⟩ : ∃ paid, decreaseBalance state index reward = .ok paid :=
      ⟨_, decreaseBalance_eq_ok_iff.mpr ⟨here, rfl⟩⟩
    obtain ⟨_, paidEq⟩ := decreaseBalance_eq_ok_iff.mp paidOk
    have sizes := (sameSizes_decreaseBalance paidOk).2
    obtain ⟨after, restOk⟩ := foldlM_applySyncReward_exists_ok
      (reward := reward) (share := share) members paid
      (by rw [sizes]; exact chosen)
      (fun member listed => by rw [sizes]; exact inside member (List.mem_cons_of_mem _ listed))
      (fun balance member => by
        rw [paidEq] at member
        rcases Array.mem_or_eq_of_mem_set (by simpa [BeaconState.putBalance] using member) with
          old | rfl
        · have := room _ old
          omega
        · have := room _ (Array.getElem_mem here)
          rw [Uint64.toNat_saturatingSub]
          omega)
    refine ⟨after, ?_⟩
    rw [List.foldlM_cons, (applySyncReward_ok_iff_of_unsigned rfl).mpr paidOk]
    exact restOk

/-- A valid sync aggregate succeeds when its reward has a value and each balance has room. -/
private theorem processSyncAggregate_exists_ok {during : .altair ≤ fork ∧ fork < .izar}
    {aggregate : SyncAggregate preset}
    -- The reward of one participant has a value.
    (rewarded : ∃ reward, syncParticipantReward state = .ok reward)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The registry and the balances have one entry for each validator.
    (matched : BalancesMatch state)
    -- Each key of the current sync committee is the key of a validator.
    (keys : ∀ key ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
      key ∈ validatorKeys state)
    -- The proposer is computed and is in the registry.
    (chosen : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- Each balance can grow by `2^59` and stay within 64 bits.
    (balances : ∀ balance ∈ state.balances.data, balance.toNat + 2 ^ 59 ≤ 2 ^ 64)
    -- The sync aggregate is valid on the state.
    (valid : ValidSyncAggregate config checks state during aggregate) :
    -- The sync aggregate then processes.
    ∃ after, processSyncAggregate config checks state during aggregate = .ok after := by
  obtain ⟨pubkeys, domain, root, signingRoot, pubkeysOk, domainOk, rootOk, signingRootOk,
    verified⟩ := valid.signed
  obtain ⟨proposer, proposerOk, proposerInside⟩ := chosen
  unfold BalancesMatch at matched
  obtain ⟨reward, rewardOk⟩ := rewarded
  obtain ⟨share, shareOk, shareEq⟩ := BlockLedger.syncProposerReward_of_participant rewardOk
  -- Each key of the committee names a validator of the registry.
  obtain ⟨members, membersOk, inside⟩ := mapM_exists_ok_forall
    (f := validatorIndexOfPubkey state)
    (holds := fun index : ValidatorIndex => index.toNat < state.validators.data.size)
    (state.currentSyncCommittee during).value.pubkeys.toList
    fun pubkey member => validatorIndexOfPubkey_exists within
      (List.mem_map.mp (keys pubkey member))
  have arrayMembers : (state.currentSyncCommittee during).value.pubkeys.toArray.mapM
      (validatorIndexOfPubkey state) = .ok members.toArray := by
    rw [Array.mapM_eq_mapM_toList]
    exact congrArg (List.toArray <$> ·) membersOk
  -- The proposer earns at most as much as each member, so all rewards are below `2^59`.
  have total := syncParticipantReward_mul_lt rewardOk
  have shareLe : share.toNat ≤ reward.toNat := by
    rw [shareEq, show PROPOSER_WEIGHT.toNat = 8 from rfl,
      show WEIGHT_DENOMINATOR.toNat = 64 from rfl]
    omega
  have count : (members.toArray.zip aggregate.syncCommitteeBits.bits.toArray).toList.length ≤
      preset.SYNC_COMMITTEE_SIZE.toNat := by
    simp only [Array.length_toList, Array.size_zip, Vector.size_toArray]
    exact Nat.min_le_right _ _
  have paid := Nat.mul_le_mul count (Nat.add_le_add_left shareLe reward.toNat)
  rw [Nat.mul_add preset.SYNC_COMMITTEE_SIZE.toNat] at paid
  obtain ⟨after, folded⟩ := foldlM_applySyncReward_exists_ok (reward := reward) (share := share)
    (proposer := proposer)
    (members.toArray.zip aggregate.syncCommitteeBits.bits.toArray).toList state (by omega)
    (fun ⟨index, bit⟩ listed => by
      rw [matched]
      exact inside index (List.of_mem_zip (by simpa using listed)).1)
    fun balance member => by
      have := balances balance member
      omega
  refine ⟨after, processSyncAggregate_eq_result
    { pubkeys, domain, root, signingRoot, reward, proposerReward := share,
      members := members.toArray, next := after, pubkeysOk, domainOk, rootOk, signingRootOk,
      verified, rewardOk, proposerRewardOk := shareOk, membersOk := arrayMembers, nextOk := ?_ }⟩
  rw [proposerOk, ← Array.foldlM_toList]
  exact folded

/-! ## The steps of a block before its sync aggregate -/

/-- A step that keeps what the conditions on a sync aggregate and its rewards read. -/
private def SyncKept (state after : BeaconState preset fork) : Prop :=
  Frame state after ∧ after.blockRoots = state.blockRoots ∧ ActiveStep state after ∧
    Steady state after

private theorem SyncKept.refl (state : BeaconState preset fork) : SyncKept state state :=
  ⟨.refl _, rfl, .refl _, .refl _⟩

private theorem SyncKept.trans {first second third : BeaconState preset fork}
    (one : SyncKept first second) (two : SyncKept second third) : SyncKept first third :=
  ⟨one.1.trans two.1, two.2.1.trans one.2.1, one.2.2.1.trans two.2.2.1,
    one.2.2.2.trans two.2.2.2⟩

private theorem SyncKept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ s x t, step s x = .ok t → SyncKept s t) {items : List α}
    (ok : items.foldlM step state = .ok after) : SyncKept state after :=
  foldlM_ok_rel SyncKept .refl .trans each ok

/-- The steps of a block before its operations keep what a sync aggregate reads. -/
private theorem SyncKept.operationsInput {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) : SyncKept state input :=
  ⟨(frame_operationsInput started).toFrame, (frame_operationsInput started).blockRoots,
    activeStep_operationsInput started,
    started.step_of Steady Steady.refl Steady.trans (fun _ ok => effectiveKept_parentPayload ok)
      (fun ok => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
        exact .of_validators rfl)
      (fun _ ok => .of_validators (processBlockExecution_validators ok))
      (fun ok => by
        obtain ⟨_, rfl⟩ := processRandao_eq ok
        exact .of_validators rfl)
      (fun _ ok => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
        exact .of_validators (by rw [← rest]))⟩

/-- So do the operations. -/
private theorem SyncKept.operations {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork} {parentSlot : Slot}
    (run : OperationsGloasRun config checks state body gloas parentSlot) :
    SyncKept state run.result := by
  rw [run.result_eq_changed]
  exact (SyncKept.foldlM (fun _ _ _ ok => ⟨(frame_processProposerSlashing ok).toFrame,
      (frame_processProposerSlashing ok).blockRoots, activeStep_processProposerSlashing ok,
      effectiveKept_proposerSlashing ok, (sameSizes_processProposerSlashing ok).1⟩)
      run.proposerSlashedOk).trans <|
    (SyncKept.foldlM (fun _ _ _ ok => ⟨(frame_processAttesterSlashing ok).toFrame,
      (frame_processAttesterSlashing ok).blockRoots, activeStep_processAttesterSlashing ok,
      effectiveKept_attesterSlashing ok, (sameSizes_processAttesterSlashing ok).1⟩)
      run.attesterSlashedOk).trans <|
    (SyncKept.foldlM (fun _ _ _ ok => ⟨frame_processAttestation ok,
      (payloadInputs_processAttestation ok).blockRoots, activeStep_processAttestation ok,
      .of_validators (processAttestation_registry ok).1⟩) run.attestedOk).trans <|
    (SyncKept.foldlM (fun _ _ _ ok => ⟨(frame_processVoluntaryExit ok).toFrame,
      (frame_processVoluntaryExit ok).blockRoots, activeStep_processVoluntaryExit ok,
      effectiveKept_voluntaryExit ok, (sameSizes_processVoluntaryExit ok).1⟩)
      run.exitedOk).trans <|
    SyncKept.foldlM (fun _ _ _ ok => ⟨(frame_processBlsToExecutionChange ok).toFrame,
      (frame_processBlsToExecutionChange ok).blockRoots, activeStep_processBlsToExecutionChange ok,
      effectiveKept_blsChange ok, (sameSizes_processBlsToExecutionChange ok).1⟩) run.changedOk

/-- The operations after the attestations keep the balances. -/
private theorem balances_result_eq_attested {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork} {parentSlot : Slot}
    (run : OperationsGloasRun config checks state body gloas parentSlot) :
    run.result.balances = run.attested.balances := by
  let Same := fun a b : BeaconState preset fork => b.balances = a.balances
  have trans {a b c} (one : Same a b) (two : Same b c) : Same a c := two.trans one
  rw [run.result_eq_changed]
  exact trans (foldlM_ok_rel Same (fun _ => rfl) trans (fun _ _ _ ok =>
      balances_initiateValidatorExit (processVoluntaryExit_initiates ok)) run.exitedOk)
    (foldlM_ok_rel Same (fun _ => rfl) trans (fun _ _ _ ok => by
      obtain ⟨change, rfl⟩ := processBlsToExecutionChange_ok ok
      obtain ⟨_, set⟩ := setValidator_ok change.nextOk
      exact congrArg (·.balances) set) run.changedOk)

/-- **The valid sync aggregate of a Gloas or Heze block succeeds** after the operations.

The aggregate is valid on the state before the block, and that state has the room for it. -/
theorem OperationsGloasRun.processSyncAggregate_exists_ok_of_valid {budget scoreBound : Nat}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input : BeaconState preset fork} {parentSlot : Slot}
    -- The block is from Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is from Altair and before Izar.
    {during : .altair ≤ fork ∧ fork < .izar}
    -- The steps before the sync aggregate succeed.
    (started : OperationsInput config checks engine state block input)
    (run : OperationsGloasRun config checks input block.body gloas parentSlot)
    -- The state before the block has what the rewards of a sync aggregate need.
    (room : SyncAggregateRoom budget scoreBound state during)
    -- Each balance after the attestations has room for `2^59` more.
    (balances : ∀ balance ∈ run.attested.balances.data, balance.toNat + 2 ^ 59 ≤ 2 ^ 64)
    -- The sync aggregate of the block is valid on the state before the block.
    (valid : ValidSyncAggregate config checks state during (block.body.syncAggregate during)) :
    -- The sync aggregate of the block then processes after the operations.
    ∃ after, processSyncAggregate config checks run.result during
      (block.body.syncAggregate during) = .ok after := by
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) gloas
  have beforePq : fork < .pq := Nat.lt_trans during.2 (by decide)
  have operated : processOperations config checks input block.body parentSlot =
      .ok run.result := by
    rw [processOperations, dite_eq_left gloas]
    exact processOperationsGloas_eq_result run
  obtain ⟨frame, roots, active, steady⟩ :=
    (SyncKept.operationsInput started).trans (SyncKept.operations run)
  have committees : SameDraws state run.result :=
    SameDraws.laws.trans (started.step_of SameDraws SameDraws.laws.refl
      (fun one two => SameDraws.laws.trans one two)
      (fun _ ok => (SameSyncCommittees.processParentExecutionPayload ok).draws)
      (fun ok => (SameSyncCommittees.processBlockHeader ok).draws)
      (fun _ ok => (SameSyncCommittees.processBlockExecution ok).draws)
      (fun ok => (SameSyncCommittees.processRandao ok).draws)
      (fun _ ok => SameSyncCommittees.processEth1Data ok))
      (SameSyncCommittees.processOperations operated).1.draws
  have committee := congrFun committees.1 during
  obtain ⟨proposer, proposerOk, proposerInside⟩ := room.proposer
  refine processSyncAggregate_exists_ok ?_ ?_ (frame.balancesMatch room.holds.matched) ?_
    ⟨proposer, ?_, by rw [steady.2]; exact proposerInside⟩
    (by rw [balances_result_eq_attested run]; exact balances) ?_
  · -- The reward reads the total active balance, which the steps keep.
    rw [BlockLedger.syncParticipantReward_congr
      (total_congr_of_lt beforePq active.1 active.2 steady.1)]
    exact syncParticipantReward_exists beforePq room.holds
      (fun izar => absurd izar (Nat.not_le_of_lt during.2)) room.increment room.scaled
      room.incrementLe room.slots room.members (by omega) room.fits
  · unfold BeaconState.RegistryWithinLimit
    rw [steady.2]
    exact room.holds.within
  · intro key member
    rw [committee] at member
    exact frame.pubkeysPrefix.subset (room.keys key member)
  · rw [← proposerOk]
    simp only [getBeaconProposerIndex, fulu, ↓reduceDIte, frame.slot, committees.2.2.1]
  · obtain ⟨pubkeys, domain, root, signingRoot, pubkeysOk, domainOk, rootOk, signingRootOk,
      verified⟩ := valid.signed
    refine ⟨pubkeys, domain, root, signingRoot, by rw [committee]; exact pubkeysOk, ?_, ?_,
      signingRootOk, verified⟩
    · rw [← domainOk]
      simp only [getDomain, getCurrentEpoch, frame.slot, frame.forkVersions,
        frame.genesisValidatorsRoot]
    · rw [getBlockRootAtSlot_congr frame.slot roots, frame.slot]
      exact rootOk

end EthLib.Consensus
