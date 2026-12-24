module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ParentPayload
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Signed
-- The proofs read the private split of the expected withdrawals into those of a builder.
import all EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals

/-!
# Proofs: the bid of a valid block from Gloas passes

The bid is checked after the parent payload and the withdrawals of the block.

Its conditions here read the state before both, so the proofs carry what a builder can pay.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-! ## A builder that can pay an amount -/

-- The payment of the parent may queue the value of the latest bid of the builder.
--
-- A deposit raises the balance of the builder, and no exit request may come from its address.
--
-- The withdrawals lower its balance by what they take off its debt.

/-- A builder at an index holds the record of a given one, and its balance covers an amount.

The balance also covers all that the builder owes.

The record may differ from the given one in its balance only. -/
def BuilderCanPay (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) (builder : Builder) (amount : Nat) : Prop :=
  ∃ balance : Gwei,
    (state.builders gloas).data[index.toNat]? = some { builder with balance } ∧
      pendingBuilderTotal state gloas index + amount ≤ balance.toNat

/-- A step that keeps the builders, their payments and their withdrawals keeps what one can pay. -/
theorem BuilderCanPay.of_eq {index : BuilderIndex} {builder : Builder} {amount : Nat}
    (builders : after.builders = state.builders)
    (payments : after.builderPendingPayments = state.builderPendingPayments)
    (withdrawals : after.builderPendingWithdrawals = state.builderPendingWithdrawals)
    (pays : BuilderCanPay state gloas index builder amount) :
    BuilderCanPay after gloas index builder amount := by
  obtain ⟨balance, found, enough⟩ := pays
  exact ⟨balance, by rw [builders]; exact found,
    by simpa only [pendingBuilderTotal, payments, withdrawals] using enough⟩

/-- The payment of the parent takes at most the value that an old parent adds. -/
private theorem BuilderCanPay.settleParentPayment {index : BuilderIndex} {builder : Builder}
    {amount : Nat}
    (pays : BuilderCanPay state gloas index builder (lateParentValue state gloas index + amount))
    (computed : settleParentPayment state gloas = .ok after) :
    BuilderCanPay after gloas index builder amount := by
  obtain ⟨balance, found, enough⟩ := pays
  have total := pendingBuilderTotal_settleParentPayment_le computed index
  exact ⟨balance, by rw [settleParentPayment_builders computed]; exact found, by omega⟩

/-- Writing a builder at another position keeps what a builder can pay. -/
private theorem BuilderCanPay.putBuilder {index : BuilderIndex} {builder other : Builder}
    {amount position : Nat} {inside : position < (state.builders gloas).data.size}
    (pays : BuilderCanPay state gloas index builder amount) (apart : position ≠ index.toNat) :
    BuilderCanPay (state.putBuilder gloas position inside other) gloas index builder amount := by
  obtain ⟨balance, found, enough⟩ := pays
  exact ⟨balance, by simpa [BeaconState.putBuilder, apart] using found, enough⟩

/-- Registering a builder keeps what a builder that has not started to exit can pay.

A new builder takes the place only of a builder that can already withdraw. -/
private theorem BuilderCanPay.addBuilderToRegistry {index : BuilderIndex} {builder : Builder}
    {amount : Nat} {pubkey : Cryptography.Bls.BLSPubkey} {version : UInt8}
    {address : ExecutionAddress} {deposited : Gwei} {slot : Slot} {xmssPubkey : XMSSPubkey}
    (pays : BuilderCanPay state gloas index builder amount)
    (stays : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    (computed : addBuilderToRegistry state gloas pubkey version address deposited slot xmssPubkey =
      .ok after) :
    BuilderCanPay after gloas index builder amount ∧
      getIndexForNewBuilder state gloas ≠ index.toNat := by
  obtain ⟨balance, found, enough⟩ := pays
  have insideIndex := (Array.getElem?_eq_some_iff.mp found).1
  have apart : getIndexForNewBuilder state gloas ≠ index.toNat := by
    intro same
    have inside : getIndexForNewBuilder state gloas < (state.builders gloas).data.size := by omega
    have reusable := isReusableBuilder_of_getIndexForNewBuilder_lt inside
    simp only [same] at reusable
    rw [Array.getElem?_eq_getElem insideIndex, Option.some.injEq] at found
    rw [found] at reusable
    simp only [isReusableBuilder, stays, Bool.and_eq_true, decide_eq_true_eq] at reusable
    exact early (Uint64.eq_of_le_max reusable.1)
  simp only [Consensus.addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · cases computed
    exact ⟨BuilderCanPay.putBuilder ⟨balance, found, enough⟩ apart, apart⟩
  · cases computed
    refine ⟨⟨balance, ?_, enough⟩, apart⟩
    simp only [Array.getElem?_push]
    rw [ite_eq_right (by omega)]
    exact found

/-- A builder deposit keeps what a builder that has not started to exit can pay. -/
private theorem BuilderCanPay.processBuilderDepositRequest
    {index : BuilderIndex} {builder : Builder} {amount : Nat} {request : BuilderDepositRequest}
    (pays : BuilderCanPay state gloas index builder amount)
    (stays : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    BuilderCanPay after gloas index builder amount := by
  unfold Consensus.processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact pays
  unfold applyBuilderDepositRequest at computed
  dsimp only at computed
  split at computed
  · by_cases izar : .izar ≤ fork
    rotate_left
    · -- Before Izar the key registers a builder, or nothing changes.
      simp only [izar, ↓reduceIte] at computed
      obtain ⟨verdict, -, computed⟩ := bind_ok_iff.mp computed
      split at computed
      · exact (pays.addBuilderToRegistry stays early computed).1
      · cases computed
        exact pays
    simp only [izar, ↓reduceIte] at computed
    obtain ⟨position, checked, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨added, addedOk, exited⟩ := bind_ok_iff.mp rest
    rw [liftAccessor_ok, liftArith, mapError_ok_iff] at checked
    have value := (Uint64.ofNatChecked_ok_iff.mp checked).2
    obtain ⟨kept, apart⟩ := pays.addBuilderToRegistry stays early addedOk
    split at exited
    · obtain ⟨inside, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp (liftAccessor_ok.mp exited)
      exact kept.putBuilder (by omega)
    · cases exited
      exact kept
  · rename_i position _
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · cases computed
      exact pays
    by_cases same : position.val = index.toNat
    · -- A deposit to this builder raises its balance.
      obtain ⟨balance, found, enough⟩ := pays
      have read : (state.builders gloas).data[position] = { builder with balance } := by
        have read := found
        rw [← same, Array.getElem?_eq_getElem position.isLt, Option.some.injEq] at read
        exact read
      simp only [read, stays, ne_eq, not_true_eq_false, false_and, ↓reduceIte, bind_ok_iff,
        liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff, pure, Except.pure,
        Except.ok.injEq] at computed
      obtain ⟨_, rfl, raised, ⟨_, sum⟩, rfl⟩ := computed
      refine ⟨raised, ?_, ?_⟩
      · simp [BeaconState.putBuilder, same, stays]
      · change pendingBuilderTotal state gloas index + amount ≤ _
        omega
    · split at computed
      all_goals
        simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
      · obtain ⟨_, _, _, _, rfl⟩ := computed
        exact pays.putBuilder same
      · obtain ⟨_, _, _, _, rfl⟩ := computed
        exact pays.putBuilder same

/-- An exit request that names another key keeps what a builder can pay.

So does one that names its key from another address than its own. -/
private theorem BuilderCanPay.processBuilderExitRequest {index : BuilderIndex} {builder : Builder}
    {amount : Nat} {request : BuilderExitRequest}
    (pays : BuilderCanPay state gloas index builder amount)
    (size : (state.builders gloas).data.size < 2 ^ 64)
    (other : request.pubkey = builder.pubkey → request.sourceAddress ≠ builder.executionAddress)
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BuilderCanPay after gloas index builder amount := by
  rcases processBuilderExitRequest_cases computed with rfl |
    ⟨position, located, active, address, -, exited⟩
  · exact pays
  obtain ⟨inside, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
  refine pays.putBuilder fun same => ?_
  -- The request names the key of the builder at the position it exits.
  obtain ⟨balance, found, -⟩ := pays
  have named := (Array.findFinIdx?_eq_some_iff.mp located).1
  rw [beq_iff_eq] at named
  rw [toNat_toUInt64 (Nat.lt_trans position.isLt size)] at same
  rw [← same, Array.getElem?_eq_getElem position.isLt, Option.some.injEq] at found
  have key : (state.builders gloas).data[position].pubkey = builder.pubkey :=
    congrArg (·.pubkey) found
  have source : (state.builders gloas).data[position].executionAddress = builder.executionAddress :=
    congrArg (·.executionAddress) found
  exact other (named.symm.trans key) (address.symm.trans source)

/-- The withdrawals keep what a builder that has not started to exit can pay.

They lower its balance by what they take off its debt. -/
private theorem BuilderCanPay.processWithdrawals {index : BuilderIndex} {builder : Builder}
    {amount : Nat} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (pays : BuilderCanPay state gloas index builder amount)
    (stays : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    (settled : BuilderDebtSettled state gloas)
    (validatorsFit : state.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (state.builders gloas).data.size ≤ 2 ^ 40)
    (computed : processWithdrawals state capella payload = .ok after) :
    BuilderCanPay after gloas index builder amount := by
  cases full : isParentBlockFull state gloas
  · rw [processWithdrawals_of_parentEmpty payload gloas full, Except.ok.injEq] at computed
    exact computed ▸ pays
  obtain ⟨balance, found, enough⟩ := pays
  obtain ⟨expected, expectedOk, appliedOk, -⟩ := processWithdrawals_recorded gloas full computed
  have member : index.toNat < (state.builders gloas).data.size :=
    (Array.getElem?_eq_some_iff.mp found).1
  have payments := processWithdrawals_payments gloas computed
  have queue := (applyExpectedWithdrawals_builderQueues gloas appliedOk).2
  -- The step drops from what the builder owes the queued withdrawals that it pays.
  have total : pendingBuilderTotal after gloas index +
      owedBy index ((state.builderPendingWithdrawals gloas).data.toList.take
        expected.processedBuilderWithdrawalsCount.toNat) =
        pendingBuilderTotal state gloas index := by
    have parts := owedBy_append (index := index)
      ((state.builderPendingWithdrawals gloas).data.toList.take
        expected.processedBuilderWithdrawalsCount.toNat)
      ((state.builderPendingWithdrawals gloas).data.toList.drop
        expected.processedBuilderWithdrawalsCount.toNat)
    rw [List.take_append_drop] at parts
    unfold pendingBuilderTotal
    rw [payments, queue]
    omega
  -- The withdrawals pay the builder only what it owes, since it cannot withdraw yet.
  have read : getBuilder state gloas index = .ok { builder with balance } :=
    getBuilder_eq_ok_iff.mpr found
  obtain ⟨prior, swept, _, _, _, sweptOk, owed, whole, -⟩ :=
    getExpectedWithdrawals_builder gloas settled validatorsFit buildersFit expectedOk member
  have none := getBuildersSweepWithdrawals_withdrawnFrom_zero sweptOk buildersFit read stays early
  have lowered := settled.processWithdrawals_builderBalance validatorsFit buildersFit full
    expectedOk computed member
  rw [whole, withdrawnFrom_append, none, owed, Nat.add_zero] at lowered
  -- The record keeps every field but the balance.
  obtain ⟨paid, kept⟩ : ∃ paid : Gwei,
      (after.builders gloas).data[index.toNat]? = some { builder with balance := paid } := by
    obtain ⟨applied, appliedOk', -, builders⟩ := applyExpectedWithdrawals_balances appliedOk
    unfold applyWithdrawals at appliedOk'
    rw [← Array.foldlM_toList] at appliedOk'
    rw [builders]
    refine foldlM_ok_invariant (fun s : BeaconState preset fork => ∃ paid : Gwei,
      (s.builders gloas).data[index.toNat]? = some { builder with balance := paid })
      (fun s withdrawal t before ok => ?_) ⟨balance, found⟩ appliedOk'
    obtain ⟨paid, before⟩ := before
    obtain ⟨run, ⟨named, inside, rfl⟩ | ⟨-, less⟩⟩ := applyWithdrawal_cases ok
    · have record := getBuilder_eq_ok_iff.mp (run.builderOk named)
      by_cases same : (convertValidatorIndexToBuilderIndex withdrawal.validatorIndex).toNat =
          index.toNat
      · rw [same, before, Option.some.injEq] at record
        exact ⟨saturatingSub paid withdrawal.amount, by
          simp [BeaconState.putBuilder, same, ← record]⟩
      · exact ⟨paid, by simpa [BeaconState.putBuilder, same] using before⟩
    · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp less
      exact ⟨paid, before⟩
  refine ⟨paid, kept, ?_⟩
  simp only [builderBalance, kept, found] at lowered
  omega

/-- The parent payload keeps what a builder can pay, beyond the value that an old parent adds.

No request of the payload may start the exit of the builder. -/
theorem BuilderCanPay.processParentExecutionPayload
    {index : BuilderIndex} {builder : Builder} {amount : Nat} {body : BeaconBlockBody preset fork}
    (pays : BuilderCanPay state gloas index builder (lateParentValue state gloas index + amount))
    (stays : builder.withdrawableEpoch = FAR_FUTURE_EPOCH)
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    (size : (after.builders gloas).data.size < 2 ^ 64)
    (other : ∀ request ∈ ((body.parentExecutionRequests gloas).builderExits gloas).data,
      request.pubkey = builder.pubkey → request.sourceAddress ≠ builder.executionAddress)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BuilderCanPay after gloas index builder amount := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, consolidated, funded, exited, _, _, _, settledOk, depositsOk,
      withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, -, rfl⟩
  · obtain ⟨balance, found, enough⟩ := pays
    exact ⟨balance, found, by omega⟩
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have paid := (pays.settleParentPayment settledOk).of_eq frame.builders frame.payments
    frame.withdrawals
  have slot : consolidated.slot = state.slot :=
    frame.slot.trans (payloadInputs_settleParentPayment settledOk).slot
  -- Deposits of builders keep the slot, so the epoch stays before the far future one.
  have deposited := foldlM_ok_invariant (fun s : BeaconState preset fork =>
      s.slot = state.slot ∧ BuilderCanPay s gloas index builder amount)
    (fun s _ _ before ok => by
      refine ⟨?_, before.2.processBuilderDepositRequest stays
        (by simpa only [getCurrentEpoch, before.1] using early) ok⟩
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact before.1) ⟨slot, paid⟩ buildersOk
  -- Exit requests keep the number of builders.
  have sizes : ∀ {s t : BeaconState preset fork} {request : BuilderExitRequest},
      Consensus.processBuilderExitRequest config s gloas request = .ok t →
        (t.builders gloas).data.size = (s.builders gloas).data.size := by
    intro s t request ok
    rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, exited⟩
    · rfl
    · obtain ⟨_, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
      simp [BeaconState.putBuilder]
  have exitSize := foldlM_ok_rel (fun s t : BeaconState preset fork =>
      (t.builders gloas).data.size = (s.builders gloas).data.size) (fun _ => rfl)
    (fun one two => two.trans one) (fun _ _ _ ok => sizes ok) exitsOk
  have few : (funded.builders gloas).data.size < 2 ^ 64 := by
    rw [← exitSize]
    exact size
  have walk : ∀ (requests : List BuilderExitRequest) {s t : BeaconState preset fork},
      (∀ request ∈ requests, request.pubkey = builder.pubkey →
        request.sourceAddress ≠ builder.executionAddress) →
      (s.builders gloas).data.size < 2 ^ 64 → BuilderCanPay s gloas index builder amount →
      requests.foldlM (Consensus.processBuilderExitRequest config · gloas ·) s = .ok t →
        BuilderCanPay t gloas index builder amount := by
    intro requests
    induction requests with
    | nil =>
      intro s t _ _ pays ok
      cases ok
      exact pays
    | cons request rest ih =>
      intro s t apart size pays ok
      rw [List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨middle, step, ok⟩ := ok
      exact ih (fun other member => apart other (List.mem_cons_of_mem _ member))
        (by rw [sizes step]; exact size)
        (pays.processBuilderExitRequest size (apart request List.mem_cons_self) step) ok
  exact (walk _ (fun request member => other request (Array.mem_toList_iff.mp member)) few
    deposited.2 exitsOk).of_eq rfl rfl rfl

/-! ## The bid -/

/-- The conditions on the bid of a block from Gloas, on the state at its slot before the block. -/
structure ValidBid (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (body : BeaconBlockBody preset fork) : Prop where
  /-- It is for the slot of the state. -/
  slot : (body.signedExecutionPayloadBid gloas).message.slot = state.slot
  /-- Its payload is a new block of the execution layer. -/
  blockHash : (body.signedExecutionPayloadBid gloas).message.blockHash ≠
    (body.signedExecutionPayloadBid gloas).message.parentBlockHash
  /-- It names the block root at the slot before that of the state. -/
  parentRoot : getBlockRootAtSlot state (state.slot - 1) =
    .ok (body.signedExecutionPayloadBid gloas).message.parentBlockRoot
  /-- It names the mix of the current epoch. -/
  randao : getRandaoMix state (getCurrentEpoch state) =
    .ok (body.signedExecutionPayloadBid gloas).message.prevRandao
  /-- It commits to at most the blobs of a block at the current epoch. -/
  blobs : (body.signedExecutionPayloadBid gloas).message.blobKzgCommitments.data.size ≤
    (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock.toNat
  /-- A bid of the proposer itself has no value and the empty signature. -/
  selfBuilt : (body.signedExecutionPayloadBid gloas).message.builderIndex =
      BUILDER_INDEX_SELF_BUILD →
    (body.signedExecutionPayloadBid gloas).message.value = 0 ∧
      (body.signedExecutionPayloadBid gloas).signatureEmpty = true
  /-- Any other bid is of an active payload builder that signed it and can pay it.

  No request of the parent payload asks to exit that builder, with its key and from its address.

  Its balance covers what it owes, the value of an old parent, the minimum and the bid. -/
  outside : (body.signedExecutionPayloadBid gloas).message.builderIndex ≠
      BUILDER_INDEX_SELF_BUILD →
    ∃ builder, getBuilder state gloas
        (body.signedExecutionPayloadBid gloas).message.builderIndex = .ok builder ∧
      builder.depositEpoch < state.finalizedCheckpoint.epoch ∧
      builder.withdrawableEpoch = FAR_FUTURE_EPOCH ∧
      builder.version = PAYLOAD_BUILDER_VERSION ∧
      (∀ request ∈ ((body.parentExecutionRequests gloas).builderExits gloas).data,
        request.pubkey = builder.pubkey → request.sourceAddress ≠ builder.executionAddress) ∧
      pendingBuilderTotal state gloas
          (body.signedExecutionPayloadBid gloas).message.builderIndex +
        lateParentValue state gloas
          (body.signedExecutionPayloadBid gloas).message.builderIndex +
        preset.MIN_DEPOSIT_AMOUNT.toNat +
        (body.signedExecutionPayloadBid gloas).message.value.toNat ≤
          builder.balance.toNat ∧
      -- The signature is a BLS one before Izar, and a leanXMSS one from Izar.
      (∀ before : fork < .izar, BlsSigned config checks state builder.pubkey DOMAIN_BEACON_BUILDER
        none (body.signedExecutionPayloadBid gloas).message
        ((body.signedExecutionPayloadBid gloas).signature before)) ∧
      ∀ izar : .izar ≤ fork, XmssSigned config checks state builder.xmssPubkey
        DOMAIN_BEACON_BUILDER none (body.signedExecutionPayloadBid gloas).message
        ((body.signedExecutionPayloadBid gloas).xmssSignature izar)

/-- The bid of a valid block passes after the parent payload, the header and the withdrawals. -/
theorem processExecutionPayloadBid_exists_ok {state parented headed withdrawn :
      BeaconState preset fork} {block : BeaconBlock preset fork}
    (valid : ValidBid config checks state gloas block.body)
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (fresh : state.latestBlockHeader.slot < state.slot)
    (early : getCurrentEpoch state ≠ FAR_FUTURE_EPOCH)
    (debt : BuilderDebtCovered state gloas)
    (validatorsFit : headed.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (headed.builders gloas).data.size ≤ 2 ^ 40)
    (parentOk : processParentExecutionPayload config checks state gloas block.body =
      .ok parented)
    (hash : parented.latestBlockHash gloas =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash)
    (headedOk : processBlockHeader parented block = .ok headed)
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (withdrawnOk : processWithdrawals headed (Nat.le_trans (by decide) gloas) payload =
      .ok withdrawn) :
    ∃ bidded, processExecutionPayloadBid config checks withdrawn gloas
      (block.body.signedExecutionPayloadBid gloas) = .ok bidded := by
  -- The three steps keep what the bid reads, but for the latest block hash.
  have parent := payloadInputs_processParentExecutionPayload parentOk
  have header := payloadInputs_processBlockHeader headedOk
  have paid := payloadInputs_processWithdrawals withdrawnOk
  have frame := ((frame_processParentExecutionPayload parentOk).trans
    (frame_processBlockHeader headedOk)).trans (frame_processWithdrawals withdrawnOk)
  have slot : withdrawn.slot = state.slot := frame.slot
  have roots : withdrawn.blockRoots = state.blockRoots :=
    paid.blockRoots.trans (header.blockRoots.trans parent.blockRoots)
  have mixes : withdrawn.randaoMixes = state.randaoMixes :=
    paid.randaoMixes.trans (header.randaoMixes.trans parent.randaoMixes)
  have latest : withdrawn.latestBlockHash gloas =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash :=
    (congrFun (paid.latestBlockHash.trans header.latestBlockHash) _).trans hash
  have epoch : getCurrentEpoch withdrawn = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have builderOk : checkBidBuilder config checks withdrawn gloas
      (block.body.signedExecutionPayloadBid gloas) = .ok () := by
    by_cases self : (block.body.signedExecutionPayloadBid gloas).message.builderIndex =
        BUILDER_INDEX_SELF_BUILD
    · obtain ⟨value, signature⟩ := valid.selfBuilt self
      simp [checkBidBuilder, self, value, signature, ensure]
    obtain ⟨builder, found, finalized, stays, version, other, enough, blsSigned, xmssSigned⟩ :=
      valid.outside self
    have pays : BuilderCanPay state gloas
        (block.body.signedExecutionPayloadBid gloas).message.builderIndex builder
        (lateParentValue state gloas
          (block.body.signedExecutionPayloadBid gloas).message.builderIndex +
          (preset.MIN_DEPOSIT_AMOUNT.toNat +
            (block.body.signedExecutionPayloadBid gloas).message.value.toNat)) :=
      ⟨builder.balance, getBuilder_eq_ok_iff.mp found, by omega⟩
    -- The header keeps the builders and what they owe.
    obtain ⟨settled, -, -⟩ := debt.headed parentOk headedOk
    have builders : headed.builders = parented.builders ∧
        headed.builderPendingPayments = parented.builderPendingPayments ∧
        headed.builderPendingWithdrawals = parented.builderPendingWithdrawals := by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
      exact ⟨rfl, rfl, rfl⟩
    have headedPays := (pays.processParentExecutionPayload stays early
      (Nat.lt_of_le_of_lt (builders.1 ▸ buildersFit) (by decide)) other parentOk).of_eq
        builders.1 builders.2.1 builders.2.2
    have headedSlot : headed.slot = state.slot := header.slot.trans parent.slot
    obtain ⟨balance, kept, covers⟩ := headedPays.processWithdrawals stays
      (by simpa only [getCurrentEpoch, headedSlot] using early) settled validatorsFit buildersFit
      withdrawnOk
    have read := getBuilder_eq_ok_iff.mpr kept
    have small : pendingBuilderTotal withdrawn gloas
        (block.body.signedExecutionPayloadBid gloas).message.builderIndex < 2 ^ 64 := by
      have := balance.toNat_lt
      omega
    have covered := canBuilderCoverBid_eq_ok_true_iff.mpr ⟨_, _, read,
      getPendingBalanceToWithdrawForBuilder_ok_iff.mpr ⟨small, toNat_toUInt64 small⟩,
      (by rw [toNat_toUInt64 small]; omega :
        preset.MIN_DEPOSIT_AMOUNT.toNat + (pendingBuilderTotal withdrawn gloas
          (block.body.signedExecutionPayloadBid gloas).message.builderIndex).toUInt64.toNat +
          (block.body.signedExecutionPayloadBid gloas).message.value.toNat ≤
            balance.toNat)⟩
    have verifies : verifyExecutionPayloadBidSignature config checks withdrawn gloas
        (block.body.signedExecutionPayloadBid gloas) = .ok true := by
      by_cases izar : .izar ≤ fork
      · obtain ⟨domain, root, domainOk, rootOk, verified⟩ := (xmssSigned izar).of_kept slot
          frame.forkVersions frame.genesisValidatorsRoot
        simp only [verifyExecutionPayloadBidSignature, builderSigningRoot, domainOk, rootOk, izar,
          ↓reduceDIte, getBuilderXmssPubkey, read, verified, liftAccessor, liftSsz,
          Except.mapError, bind, Except.bind, pure, Except.pure]
      · obtain ⟨domain, root, domainOk, rootOk, verified⟩ :=
          (blsSigned (Nat.lt_of_not_le izar)).of_kept slot frame.forkVersions
            frame.genesisValidatorsRoot
        simp only [verifyExecutionPayloadBidSignature, builderSigningRoot, domainOk, rootOk, izar,
          ↓reduceDIte, read, verified, liftAccessor, liftSsz, Except.mapError, bind, Except.bind,
          pure, Except.pure]
    have final : withdrawn.finalizedCheckpoint = state.finalizedCheckpoint := frame.finalized
    simp only [checkBidBuilder, self, ↓reduceIte, isActiveBuilder, read, final, finalized, stays,
      version, covered, verifies, ensure, liftAccessor, Except.mapError, bind, Except.bind,
      pure, Except.pure, beq_self_eq_true, decide_true, Bool.and_self]
  have checked : checkExecutionPayloadBid config checks withdrawn gloas
      (block.body.signedExecutionPayloadBid gloas) = .ok () := by
    refine checkExecutionPayloadBid_ok_iff.mpr
      ⟨builderOk, ?_, ?_, ?_, latest.symm, valid.blockHash, ?_, ?_⟩
    · rw [epoch]
      exact valid.blobs
    · rw [slot]
      exact valid.slot
    · rw [slot]
      exact UInt64.lt_of_le_of_lt UInt64.zero_le fresh
    · unfold getBlockRootAtSlot
      rw [slot, roots]
      exact valid.parentRoot
    · unfold getRandaoMix
      rw [epoch, mixes]
      exact valid.randao
  -- A bid with a value records its payment, at the position of its slot.
  have recorded : ∃ recorded, recordBidPayment withdrawn gloas
      (block.body.signedExecutionPayloadBid gloas).message = .ok recorded := by
    unfold recordBidPayment
    split
    · have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) gloas
      simp only [getBeaconProposerIndex, fulu, slots, bidPaymentPosition, liftAccessor,
        Except.mapError, ↓reduceDIte, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨recorded, recordOk⟩ := recorded
  simp only [processExecutionPayloadBid, checked, recordOk, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

end EthLib.Consensus
