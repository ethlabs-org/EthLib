module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Bid
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Requests
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Slashings
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.Totality.Slot
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
-- The proofs use the private rise of the three lists across a parent payload.
import all EthLib.Consensus.Proofs.Transition.Totality.RunBounds
-- The proofs use the private moves of the exit queue across the steps before the operations.
import all EthLib.Consensus.Proofs.Transition.Totality.ExitsBlock
-- The proofs use the private room of the exits across such moves.
import all EthLib.Consensus.Proofs.Transition.BlockAccepted.Room
-- The proofs use the private steps that keep the slashed balances.
import all EthLib.Consensus.Proofs.Transition.Totality.SlashedBlock
-- The proofs use the private steps that keep every slashed flag.
import all EthLib.Consensus.Proofs.Transition.SlashedExit

/-!
# Proofs: the steps of a valid block from Gloas before its operations succeed

Those steps are the parent payload, the header, the withdrawals, the bid and the RANDAO reveal.

The state that they reach keeps what the slashings of the block need:

- the room for exits and slashings, less the exits that the withdrawal requests booked;
- each slashable validator, which stays slashable;
- the proposer of the slot.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The header and the RANDAO reveal -/

/-- The conditions on the header of a block from Gloas, on the state before the block. -/
structure ValidHeader (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (block : BeaconBlock preset fork) : Prop where
  /-- The block is at the slot of the state. -/
  slot : block.slot = state.slot
  /-- The state holds no block at its slot yet. -/
  fresh : state.latestBlockHeader.slot < state.slot
  /-- The block names the proposer of the slot. -/
  proposer : getBeaconProposerIndex state = .ok block.proposerIndex
  /-- That proposer is in the registry, and not slashed. -/
  unslashed : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
    validator.slashed = false
  /-- The block names the root of the latest block header as its parent. -/
  parentRoot : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot
  /-- The body has a root: its lists have no limit in their type. -/
  sized : Sized block.body
  /-- Before Izar the reveal is the proposer's signature of the current epoch. -/
  reveal : ∀ (before : fork < .izar) (validator : Validator),
    getValidator state block.proposerIndex = .ok validator →
      BlsSigned config checks state validator.pubkey DOMAIN_RANDAO none (getCurrentEpoch state)
        (block.body.randaoReveal before)
  /-- From Izar the reveal opens the leaf of the slot under the VRF root of the proposer. -/
  vrf : ∀ izar : .izar ≤ fork, isValidVrfProof
    (getValidatorVrfRoot state (Nat.le_trans (by decide) izar) block.proposerIndex) state.slot
      (block.body.vrfReveal izar) = true

/-- The header of a valid block passes after its parent payload. -/
theorem processBlockHeader_exists_ok [LawfulSszType (BeaconBlockBody preset fork)]
    {state parented : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} (valid : ValidHeader config checks state block)
    (parentOk : processParentExecutionPayload config checks state gloas block.body =
      .ok parented) :
    ∃ headed, processBlockHeader parented block = .ok headed := by
  have kept := payloadInputs_processParentExecutionPayload parentOk
  have slot : parented.slot = state.slot := kept.slot
  have header : parented.latestBlockHeader = state.latestBlockHeader := kept.latestBlockHeader
  have proposer := (getBeaconProposerIndex_processParentExecutionPayload parentOk).trans
    valid.proposer
  -- The requests of the payload keep the proposer in the registry, and not slashed.
  obtain ⟨old, found, unslashed⟩ := valid.unslashed
  have flags : FlagsKept state parented := processParentExecutionPayload_step_of FlagsKept
    (fun _ _ => rfl) (fun one two => one.trans two) FlagsKept.keep
    (flagsLaws.processWithdrawalRequest FlagsKept.keep)
    (flagsLaws.processConsolidationRequest FlagsKept.keep) parentOk
  obtain ⟨current, read, -⟩ := validators_getElem?_of_validatorKeyFields_prefix
    (frame_processParentExecutionPayload parentOk).keyFieldsPrefix (getValidator_eq_ok_iff.mp found)
  have flag := flags block.proposerIndex.toNat
  simp only [slashedFlagAt, read, getValidator_eq_ok_iff.mp found, Option.map_some,
    Option.getD_some] at flag
  obtain ⟨bodyRoot, rooted⟩ := hashTreeRoot_total valid.sized
  simp only [processBlockHeader, ensure, valid.slot, slot, header, valid.fresh, proposer,
    valid.parentRoot, rooted, getValidator_eq_ok_iff.mpr read, flag, unslashed, liftAccessor,
    liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The RANDAO reveal of a valid block passes on a state that keeps what it reads. -/
theorem processRandao_exists_ok [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {state current : BeaconState preset fork} {block : BeaconBlock preset fork}
    (valid : ValidHeader config checks state block) (frame : Frame state current)
    (proposer : getBeaconProposerIndex current = .ok block.proposerIndex) :
    ∃ revealed, processRandao config checks current block.body = .ok revealed := by
  obtain ⟨old, found, -⟩ := valid.unslashed
  obtain ⟨validator, read, fields⟩ := validators_getElem?_of_validatorKeyFields_prefix
    frame.keyFieldsPrefix (getValidator_eq_ok_iff.mp found)
  have epoch : getCurrentEpoch current = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  have reveal : randaoRevealValid config checks current block.body block.proposerIndex validator =
      .ok true := by
    by_cases before : fork < .izar
    · obtain ⟨domain, root, domainOk, rootOk, verified⟩ := (valid.reveal before old found).of_kept
        frame.slot frame.forkVersions frame.genesisValidatorsRoot
      have key : validator.pubkey = old.pubkey := congrArg (·.1) fields
      simp only [randaoRevealValid, before, ↓reduceDIte, epoch, domainOk, rootOk, key, verified,
        liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure]
    · have izar := Nat.le_of_not_lt before
      have root : getValidatorVrfRoot current (Nat.le_trans (by decide) izar)
          block.proposerIndex =
            getValidatorVrfRoot state (Nat.le_trans (by decide) izar) block.proposerIndex := by
        simp only [getValidatorVrfRoot, read, getValidator_eq_ok_iff.mp found]
        exact congrArg (·.2.2) fields
      rw [randaoRevealValid_of_pq_le izar, root, frame.slot, valid.vrf izar]
  obtain ⟨mix, mixOk⟩ := readCircular_total current.randaoMixes.elements (getCurrentEpoch current)
  obtain ⟨mixes, mixesOk⟩ := writeCircularRooted_total current.randaoMixes
    (getCurrentEpoch current) (block.body.mixReveal mix)
  simp only [processRandao, proposer, getValidator_eq_ok_iff.mpr read, reveal, getRandaoMix, mixOk,
    mixesOk, ensure, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure,
    ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ## The steps before the operations -/

/-- The parent payload keeps the votes on the deposit contract. -/
private theorem eth1DataVotes_processParentExecutionPayload {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    after.eth1DataVotes = state.eth1DataVotes := by
  let Same (s t : BeaconState preset fork) : Prop := t.eth1DataVotes = s.eth1DataVotes
  have folds : ∀ {α : Type} {run : BeaconState preset fork → α → Except TransitionError _}
      (_ : ∀ s x t, run s x = .ok t → Same s t) {items : List α} {s t : BeaconState preset fork},
      items.foldlM run s = .ok t → Same s t := fun keeps _ _ _ ok =>
    foldlM_ok_rel Same (fun _ => rfl) (fun one two => two.trans one) keeps ok
  have writes : ∀ {s t : BeaconState preset fork}, WritesRegistry s t → Same s t :=
    fun step => step.keeps fun _ _ => rfl
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, -, rfl⟩
  · rfl
  have one : Same state settled := by rw [settleParentPayment_eq settledOk]
  have two := folds (fun _ _ _ ok => by
    obtain ⟨_, _, rfl⟩ := processDepositRequest_fields ok
    rfl) depositsOk
  have three :=
    folds (fun _ _ _ ok => writes (writesRegistry_processWithdrawalRequest ok)) withdrawalsOk
  have four :=
    folds (fun _ _ _ ok => writes (writesRegistry_processConsolidationRequest ok)) consolidationsOk
  have five := folds (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    rfl) buildersOk
  have six := folds (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
    rfl) exitsOk
  exact six.trans (five.trans (four.trans (three.trans (two.trans one))))

/-- The withdrawals keep the votes on the deposit contract. -/
private theorem eth1DataVotes_processWithdrawals {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    after.eth1DataVotes = state.eth1DataVotes :=
  processWithdrawals_of (fun s t => t.eth1DataVotes = s.eth1DataVotes) rfl (fun _ applied =>
    applyExpectedWithdrawals_of_setters (fun s t => t.eth1DataVotes = s.eth1DataVotes)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun withdrawn => by rw [applyWithdrawal_eq withdrawn]) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied) computed

/-- What the steps of a block before its operations need of the state, beyond the block. -/
structure StartRoom (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (body : BeaconBlockBody preset fork) : Prop where
  /-- The state keeps the invariant of the transition. -/
  invariant : Invariant state
  /-- The registry has at most `2^40` validators. -/
  validators : state.validators.data.size ≤ 2 ^ 40
  /-- The builders have room for the parent payload. -/
  builders : BuilderRoom config state gloas body
  /-- The indices of one payload of withdrawals fit 64 bits. -/
  withdrawalIndex : (state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)).toNat +
    preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64
  /-- The pending partial withdrawals are within their limit. -/
  partials : (state.pendingPartialWithdrawals (Nat.le_trans (by decide) gloas)).data.size ≤
    preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat
  /-- The current epoch is before the far future one. -/
  early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH
  /-- Before Heze the votes on the deposit contract leave room for one more in the period. -/
  votes : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
    preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat
  /-- The slots of that period fit 64 bits. -/
  period : fork < .hegota →
    preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64

/-- **The steps of a valid block before its operations succeed**, once its requests do. -/
theorem operationsInput_exists_of_valid [LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {engine : ExecutionEngine preset fork}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {gloas : .glamsterdam ≤ fork}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0) (fits : preset.WithdrawalsFit)
    (header : ValidHeader config checks state block)
    (parent : ValidParent config state gloas block.body)
    (bid : ValidBid config checks state gloas block.body)
    (room : StartRoom config state gloas block.body)
    (requests : ParentRequestsPass config state gloas block.body) :
    ∃ input, OperationsInput config checks engine state block input := by
  obtain ⟨parented, parentOk, hash⟩ := processParentExecutionPayload_exists_ok (checks := checks)
    slots parent room.builders requests room.validators
  obtain ⟨headed, headedOk⟩ := processBlockHeader_exists_ok header parentOk
  obtain ⟨_, found, -⟩ := header.unslashed
  have nonempty : 0 < state.validators.data.size := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  obtain ⟨withdrawn, withdrawnOk⟩ := processWithdrawals_exists_ok_of_parent fits room.invariant
    nonempty room.validators room.builders.builders room.builders.payments.covered
    room.builders.payments.queued room.withdrawalIndex room.partials parentOk headedOk
    (Nat.le_trans (by decide) gloas) (fun before => absurd gloas (Nat.not_le_of_lt before))
  -- The requests add no validator, and at most their deposits of builders.
  have size : headed.validators.data.size = state.validators.data.size :=
    (sameSizes_processBlockHeader headedOk).1.trans (effectiveKept_parentPayload parentOk).2
  have few : (headed.builders gloas).data.size ≤ 2 ^ 40 := by
    have rise := (listsRise_processParentExecutionPayload parentOk).builders gloas
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact rise.trans room.builders.builders
  obtain ⟨bidded, biddedOk⟩ := processExecutionPayloadBid_exists_ok bid slots header.fresh
    room.early room.builders.payments.covered (by rw [size]; exact room.validators) few parentOk
    hash headedOk withdrawnOk
  have executedOk : processBlockExecution config checks engine headed block.body
      (Nat.le_trans (by decide) gloas) =
      .ok bidded := by
    simp only [processBlockExecution, gloas, ↓reduceDIte]
    exact bind_ok_iff.mpr ⟨withdrawn, withdrawnOk, biddedOk⟩
  -- The steps keep the slot and the lookahead, so the proposer.
  have proposer : getBeaconProposerIndex bidded = .ok block.proposerIndex := by
    rw [← header.proposer, ← getBeaconProposerIndex_processParentExecutionPayload parentOk]
    have headedSlot : headed.slot = parented.slot :=
      (payloadInputs_processBlockHeader headedOk).slot
    have headedLookahead : headed.proposerLookahead = parented.proposerLookahead :=
      (payloadInputs_processBlockHeader headedOk).proposerLookahead
    have paid := payloadInputs_processWithdrawals withdrawnOk
    obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq biddedOk
    have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) gloas
    simp only [getBeaconProposerIndex, fulu, ↓reduceDIte, paid.slot, paid.proposerLookahead,
      headedSlot, headedLookahead]
  have frame := ((frame_processParentExecutionPayload parentOk).trans
    (frame_processBlockHeader headedOk)).trans (frame_processBlockExecution executedOk)
  obtain ⟨revealed, revealedOk⟩ := processRandao_exists_ok (config := config) (checks := checks)
    header frame.toFrame proposer
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  -- Before Heze the vote on the deposit contract passes, since the steps before it keep the votes.
  obtain ⟨voted, votedOk⟩ : ∃ voted, (if early : fork < .hegota then
      processEth1Data early revealed block.body else pure revealed) = .ok voted := by
    by_cases early : fork < .hegota
    rotate_left
    · exact ⟨revealed, by simp only [early, ↓reduceDIte]; rfl⟩
    simp only [early, ↓reduceDIte]
    refine processEth1Data_exists_ok early ?_ (room.period early)
    have kept : revealed.eth1DataVotes = state.eth1DataVotes := by
      obtain ⟨_, rfl⟩ := processRandao_eq revealedOk
      obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq biddedOk
      refine (eth1DataVotes_processWithdrawals withdrawnOk).trans (Eq.trans ?_
        (eth1DataVotes_processParentExecutionPayload parentOk))
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
      rfl
    rw [kept]
    exact room.votes early
  exact ⟨voted, parented, headed, bidded, revealed, by simp only [gloas, ↓reduceDIte, parentOk],
    headedOk, by simp only [bellatrix, ↓reduceDIte, executedOk], revealedOk, votedOk⟩

/-! ## What the steps keep for the operations -/

section Kept

variable {engine : ExecutionEngine preset fork} {state input : BeaconState preset fork}
  {block : BeaconBlock preset fork}

/-- The steps before the operations do not raise the sum of the balances. -/
theorem balanceSum_operationsInput_le
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (matched : BalancesMatch state)
    (started : OperationsInput config checks engine state block input) :
    balanceSum input ≤ balanceSum state := by
  obtain ⟨-, -, down⟩ := operationsInput_proposer apart started
  exact balanceSum_le_of_down matched ((frame_operationsInput started).balancesMatch matched)
    started.validators_size_eq down

/-- The steps before the operations keep the room for slashings.

The room for exits must also cover the withdrawal requests of the parent payload. -/
theorem SlashingRoom.operationsInput (gloas : .glamsterdam ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (room : SlashingRoom config state)
    (exits : ExitRoom config state (partialExitCost preset (balanceSum state) block.body))
    (started : OperationsInput config checks engine state block input) :
    SlashingRoom config input := by
  obtain ⟨⟨slashings, effective, -⟩, size⟩ := Kept.operationsInput started
  have frame := (frame_operationsInput started).toFrame
  have epoch : getCurrentEpoch input = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  have unslashed : unslashedBalanceSum input input.validators.data.size ≤
      unslashedBalanceSum state state.validators.data.size := by
    rw [size, unslashedBalanceSum_eq, unslashedBalanceSum_eq]
    exact Base.sum_map_le_sum_map fun j member =>
      unslashedAt_le effective frame (List.mem_range.mp member)
  have slashedSame : slashedBalanceSum input = slashedBalanceSum state := by
    simp only [slashedBalanceSum, slashings]
  have paid := balanceSum_operationsInput_le apart room.matched started
  have slashed := room.slashed
  have balances := room.balances
  obtain ⟨proposer, -, -⟩ := operationsInput_proposer apart started
  refine ⟨ExitRoom.of_moves (cost := partialExitCost preset (balanceSum state) block.body)
      (by simpa using exits) (fun ceiling => ?_) size effective (setsKept_operationsInput started)
      frame.slot, frame.balancesMatch room.matched, by rw [epoch]; exact room.window, room.vector,
    room.reward, by omega, by omega, block.proposerIndex, proposer, ?_⟩
  · have moves := moves_operationsInput (start := state) (ceiling := ceiling) exits.rates
      (Nat.le_refl (balanceSum state)) started
    rwa [ite_eq_left gloas] at moves
  · -- The header reads the proposer in the registry, whose size the steps keep.
    obtain ⟨run, -⟩ := started.exists_run
    obtain ⟨-, -, -, -, _, found, -⟩ := processBlockHeader_checks run.headedOk
    have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
    rw [(effectiveKept_parentPayload (run.parentedOk gloas)).2] at inside
    omega

/-- A validator that is slashable before the block is slashable where the operations start.

An exit that a request starts ends after the current epoch, and its withdrawal comes later. -/
theorem isSlashableValidator_operationsInput (gloas : .glamsterdam ≤ fork)
    (ordered : ExitsOrdered state)
    (started : OperationsInput config checks engine state block input) {index : ValidatorIndex}
    {validator : Validator} (found : getValidator state index = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true) :
    ∃ current, getValidator input index = .ok current ∧
      isSlashableValidator current (getCurrentEpoch input) = true := by
  have frame := (frame_operationsInput started).toFrame
  have epoch : getCurrentEpoch input = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  have old := getValidator_eq_ok_iff.mp found
  obtain ⟨current, read, -⟩ :=
    validators_getElem?_of_validatorKeyFields_prefix frame.keyFieldsPrefix old
  have flag := FlagsKept.operationsInput started index.toNat
  simp only [slashedFlagAt, read, old, Option.map_some, Option.getD_some] at flag
  -- Only the parent payload writes validators.
  have lives : BlockLedger.Lives state input := by
    obtain ⟨run, rfl⟩ := started.exists_run
    refine (BlockLedger.lives_processParentExecutionPayload
      (run.parentedOk gloas)).of_data_right ?_
    have voted : run.result.validators = run.revealed.validators := by
      by_cases early : fork < .hegota
      · exact congrArg (·.validators) (processEth1Data_eq (run.votedOk early)).2.2
      · rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_of_not_lt early)]
    rw [voted]
    obtain ⟨_, revealed⟩ := processRandao_eq run.revealedOk
    obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
    rw [revealed]
    change run.executed.validators.data = _
    rw [processBlockExecution_validators (run.executedOk (Nat.le_trans (by decide) gloas)), headed]
  have later := lives.later index.toNat validator current old read
  simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at slashable
  obtain ⟨⟨unslashed, active⟩, before⟩ := slashable
  refine ⟨current, getValidator_eq_ok_iff.mpr read, ?_⟩
  simp only [isSlashableValidator, epoch, flag, unslashed, later.activation, active,
    Bool.not_false, decide_true, Bool.true_and, decide_eq_true_eq]
  by_cases stays : validator.exitEpoch = FAR_FUTURE_EPOCH
  · -- The validator is active now, and stays active in the current epoch.
    have activity := (activeStep_operationsInput started).2 _
      (getCurrentEpoch_le_activityFixedEpoch state) index.toNat
    have now : isActiveValidator validator (getCurrentEpoch state) = true := by
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have := validator.withdrawableEpoch.toNat_lt
      rw [UInt64.lt_iff_toNat_lt] at before
      simp only [isActiveValidator, active, stays, decide_true, Bool.true_and,
        decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      omega
    simp only [isActiveAt, read, old, Option.map_some, Option.getD_some, now] at activity
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activity
    exact UInt64.lt_of_lt_of_le activity.2
      (frame.exitsOrdered ordered current (Array.mem_of_getElem? read))
  · rcases (later.withdrawable stays).2 with slashed | same
    · rw [flag, unslashed] at slashed
      cases slashed
    · rw [same]
      exact before

end Kept

end EthLib.Consensus
