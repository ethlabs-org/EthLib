module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Bid
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Slashings
import EthLib.Consensus.Proofs.Transition.BlockLedger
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
# Proofs: the steps of a valid Izar block before its operations succeed

Those steps are the parent payload, the header, the withdrawals, the bid and the RANDAO reveal.

The state that they reach keeps what the slashings of the block need:

- the room for exits and slashings, less the exits that the withdrawal requests booked;
- each slashable validator, which stays slashable;
- the proposer of the slot.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The header and the RANDAO reveal -/

/-- The conditions on the header of an Izar block, on the state at its slot before the block. -/
structure ValidHeader (state : BeaconState preset .pq) (block : BeaconBlock preset .pq) :
    Prop where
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
  /-- The reveal opens the leaf of the slot under the VRF root of the proposer. -/
  randao : isValidVrfProof (getValidatorVrfRoot state (by decide) block.proposerIndex) state.slot
    (block.body.vrfReveal (by decide)) = true

/-- The header of a valid block passes after its parent payload. -/
theorem processBlockHeader_exists_ok [LawfulSszType (BeaconBlockBody preset .pq)]
    {state parented : BeaconState preset .pq} {block : BeaconBlock preset .pq}
    (valid : ValidHeader state block)
    (parentOk : processParentExecutionPayload config checks state (by decide) block.body =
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
    {state current : BeaconState preset .pq} {block : BeaconBlock preset .pq}
    (valid : ValidHeader state block) (frame : Frame state current)
    (proposer : getBeaconProposerIndex current = .ok block.proposerIndex) :
    ∃ revealed, processRandao config checks current block.body = .ok revealed := by
  obtain ⟨old, found, -⟩ := valid.unslashed
  obtain ⟨validator, read, fields⟩ := validators_getElem?_of_validatorKeyFields_prefix
    frame.keyFieldsPrefix (getValidator_eq_ok_iff.mp found)
  have root : getValidatorVrfRoot current (by decide) block.proposerIndex =
      getValidatorVrfRoot state (by decide) block.proposerIndex := by
    simp only [getValidatorVrfRoot, read, getValidator_eq_ok_iff.mp found]
    exact congrArg (fun fields => fields.2.2) fields
  have reveal : randaoRevealValid config checks current block.body block.proposerIndex validator =
      .ok true := by
    rw [randaoRevealValid_of_pq_le (by decide), root, frame.slot, valid.randao]
  obtain ⟨mix, mixOk⟩ := readCircular_total current.randaoMixes.elements (getCurrentEpoch current)
  obtain ⟨mixes, mixesOk⟩ := writeCircularRooted_total current.randaoMixes
    (getCurrentEpoch current) (block.body.mixReveal mix)
  simp only [processRandao, proposer, getValidator_eq_ok_iff.mpr read, reveal, getRandaoMix, mixOk,
    mixesOk, ensure, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure,
    ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ## The steps before the operations -/

/-- What the steps of a block before its operations need of the state, beyond the block. -/
structure StartRoom (config : Config) (state : BeaconState preset .pq)
    (body : BeaconBlockBody preset .pq) : Prop where
  /-- The state keeps the invariant of the transition. -/
  invariant : Invariant state
  /-- The registry has at most `2^40` validators. -/
  validators : state.validators.data.size ≤ 2 ^ 40
  /-- The builders have room for the parent payload. -/
  builders : BuilderRoom config state (by decide) body
  /-- The indices of one payload of withdrawals fit 64 bits. -/
  withdrawalIndex : (state.nextWithdrawalIndex (by decide)).toNat +
    preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64
  /-- The pending partial withdrawals are within their limit. -/
  partials : (state.pendingPartialWithdrawals (by decide)).data.size ≤
    preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat
  /-- The current epoch is before the far future one. -/
  early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH

/-- **The steps of a valid block before its operations succeed**, once its requests do. -/
theorem operationsInput_exists_of_valid [LawfulSszType (BeaconBlockBody preset .pq)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {engine : ExecutionEngine preset .pq}
    {state : BeaconState preset .pq} {block : BeaconBlock preset .pq}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0) (fits : preset.WithdrawalsFit)
    (header : ValidHeader state block)
    (parent : ValidParent config state (by decide) block.body)
    (bid : ValidBid config checks state block.body)
    (room : StartRoom config state block.body)
    (requests : ParentRequestsPass config state (by decide) block.body) :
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
    (by decide) (fun before => absurd before (by decide))
  -- The requests add no validator, and at most their deposits of builders.
  have size : headed.validators.data.size = state.validators.data.size :=
    (sameSizes_processBlockHeader headedOk).1.trans (effectiveKept_parentPayload parentOk).2
  have few : (headed.builders (by decide)).data.size ≤ 2 ^ 40 := by
    have rise := (listsRise_processParentExecutionPayload parentOk).builders (by decide)
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact rise.trans room.builders.builders
  obtain ⟨bidded, biddedOk⟩ := processExecutionPayloadBid_exists_ok bid slots header.fresh
    room.early room.builders.payments.covered (by rw [size]; exact room.validators) few parentOk
    hash headedOk withdrawnOk
  have executedOk : processBlockExecution config checks engine headed block.body (by decide) =
      .ok bidded := by
    have gloas : Fork.glamsterdam ≤ Fork.pq := by decide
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
    have fulu : Fork.fusaka ≤ Fork.pq := by decide
    simp only [getBeaconProposerIndex, fulu, ↓reduceDIte, paid.slot, paid.proposerLookahead,
      headedSlot, headedLookahead]
  have frame := ((frame_processParentExecutionPayload parentOk).trans
    (frame_processBlockHeader headedOk)).trans (frame_processBlockExecution executedOk)
  obtain ⟨revealed, revealedOk⟩ := processRandao_exists_ok (config := config) (checks := checks)
    header frame.toFrame proposer
  exact ⟨revealed, parented, headed, bidded, revealed, parentOk, headedOk, executedOk, revealedOk,
    rfl⟩

/-! ## What the steps keep for the operations -/

section Kept

variable {engine : ExecutionEngine preset .pq} {state input : BeaconState preset .pq}
  {block : BeaconBlock preset .pq}

/-- The steps before the operations do not raise the sum of the balances. -/
theorem balanceSum_operationsInput_le
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (matched : BalancesMatch state)
    (started : OperationsInput config checks engine state block input) :
    balanceSum input ≤ balanceSum state := by
  obtain ⟨-, -, down⟩ := operationsInput_proposer apart started
  have matchedInput := (frame_operationsInput started).balancesMatch matched
  have size := started.validators_size_eq
  unfold BalancesMatch at matched matchedInput
  unfold balanceSum
  refine List.Forall₂.sum_le_sum (List.forall₂_iff_get.mpr ⟨by simp; omega, fun i lt lt' => ?_⟩)
  simp only [List.length_map, Array.length_toList] at lt lt'
  obtain ⟨later, found, le⟩ := down i _ (Array.getElem?_eq_getElem lt')
  rw [Array.getElem?_eq_getElem lt, Option.some.injEq] at found
  simp only [List.get_eq_getElem, List.getElem_map, Array.getElem_toList, found]
  exact UInt64.le_iff_toNat_le.mp le

/-- The steps before the operations keep the room for slashings.

The room for exits must also cover the withdrawal requests of the parent payload. -/
theorem SlashingRoom.operationsInput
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
    rwa [ite_eq_left (by decide)] at moves
  · -- The header reads the proposer in the registry, whose size the steps keep.
    obtain ⟨run, -⟩ := started.exists_run
    obtain ⟨-, -, -, -, _, found, -⟩ := processBlockHeader_checks run.headedOk
    have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
    rw [(effectiveKept_parentPayload (run.parentedOk (by decide))).2] at inside
    omega

/-- A validator that is slashable before the block is slashable where the operations start.

An exit that a request starts ends after the current epoch, and its withdrawal comes later. -/
theorem isSlashableValidator_operationsInput (ordered : ExitsOrdered state)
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
      (run.parentedOk (by decide))).of_data_right ?_
    rw [StateBeforeOperationsRun.result, run.votedSkipped (by decide)]
    obtain ⟨_, revealed⟩ := processRandao_eq run.revealedOk
    obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
    rw [revealed]
    change run.executed.validators.data = _
    rw [processBlockExecution_validators (run.executedOk (by decide)), headed]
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
