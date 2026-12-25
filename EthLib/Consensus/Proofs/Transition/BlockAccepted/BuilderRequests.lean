module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtBid

/-!
# Proofs: the requests of builders in a parent payload succeed

A builder deposit and a builder exit request succeed when their checked sums fit.

- A deposit adds its amount to the balance of one builder, or registers a builder.
- An exit request reads what one builder owes, and may set its withdrawable epoch.

A list of deposits succeeds when each balance has room for the amounts of the whole list.

A list of exit requests succeeds when what each builder owes fits 64 bits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}

/-! ## Deposits of builders -/

/-- The index of a new builder is at most the number of builders. -/
theorem getIndexForNewBuilder_le :
    getIndexForNewBuilder state gloas ≤ (state.builders gloas).data.size := by
  unfold getIndexForNewBuilder
  cases found : (state.builders gloas).data.findIdx? (isReusableBuilder (getCurrentEpoch state))
    with
  | none => simp [found]
  | some index =>
    simp only [found, Option.getD_some]
    exact Nat.le_of_lt (Array.findIdx?_eq_some_iff_getElem.mp found).1

/-- Each builder of a registry with one builder written is that builder or an old one. -/
private theorem mem_putBuilder {index : Nat} {inside : index < (state.builders gloas).data.size}
    {builder other : Builder}
    (member : other ∈ ((state.putBuilder gloas index inside builder).builders gloas).data) :
    other = builder ∨ other ∈ (state.builders gloas).data := by
  simp only [BeaconState.putBuilder] at member
  rcases Array.mem_or_eq_of_mem_set member with old | new
  · exact .inr old
  · exact .inl new

/-- Registering a builder succeeds below `2^64` builders, at the index for a new builder. -/
private theorem addBuilderToRegistry_exists_ok {pubkey : Cryptography.Bls.BLSPubkey}
    {version : UInt8} {address : ExecutionAddress} {amount : Gwei} {slot : Slot}
    {xmssPubkey : XMSSPubkey} {high : Nat}
    -- The registry of builders has fewer than `2^64` builders.
    (size : (state.builders gloas).data.size < 2 ^ 64)
    -- Each builder balance is at most `high`.
    (balances : ∀ builder ∈ (state.builders gloas).data, builder.balance.toNat ≤ high) :
    -- Registering the builder succeeds, with the state `after`.
    ∃ after, addBuilderToRegistry state gloas pubkey version address amount slot xmssPubkey =
        .ok after ∧
      -- The slot stays.
      after.slot = state.slot ∧
      -- The index for a new builder is inside the registry after.
      getIndexForNewBuilder state gloas < (after.builders gloas).data.size ∧
      -- The registry grows by at most one builder.
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size + 1 ∧
      -- Each builder balance after is at most `high` plus the amount.
      ∀ builder ∈ (after.builders gloas).data, builder.balance.toNat ≤ high + amount.toNat := by
  have le := getIndexForNewBuilder_le (state := state) (gloas := gloas)
  have small : getIndexForNewBuilder state gloas < 2 ^ 64 := by omega
  simp only [addBuilderToRegistry, liftAccessor, liftArith, ofNatChecked_of_lt small,
    Except.mapError, bind, Except.bind]
  split
  · rename_i inside
    refine ⟨_, rfl, rfl, by simpa [BeaconState.putBuilder] using inside,
      by simp [BeaconState.putBuilder], fun builder member => ?_⟩
    rcases mem_putBuilder member with rfl | old
    · exact Nat.le_add_left _ _
    · exact Nat.le_add_right_of_le (balances builder old)
  · refine ⟨_, rfl, rfl, by simp; omega, by simp, fun builder member => ?_⟩
    simp only [Array.mem_push] at member
    rcases member with old | rfl
    · exact Nat.le_add_right_of_le (balances builder old)
    · exact Nat.le_add_left _ _

/-- The check of a builder deposit signature gives a verdict, whatever the signature is. -/
private theorem isValidBuilderDepositSignature_exists_ok (config : Config)
    (checks : SignatureChecks) (request : BuilderDepositRequest) :
    ∃ verdict, isValidBuilderDepositSignature config checks request = .ok verdict := by
  obtain ⟨domain, domainOk⟩ := computeDomain_total config DOMAIN_BUILDER_DEPOSIT
    config.GENESIS_FORK_VERSION (Vector.replicate 32 0)
  obtain ⟨root, rootOk⟩ := computeSigningRoot_total
    (DepositMessage.mk request.pubkey request.withdrawalCredentials request.amount)
    (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  exact ⟨_, by
    simp only [isValidBuilderDepositSignature, isValidDepositMessageSignature, domainOk, rootOk,
      liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl⟩

/-- A builder deposit succeeds when each builder balance has room for its amount.

Before Izar a new key with an invalid signature changes nothing.

It adds at most one builder, and raises no balance by more than the amount. -/
theorem processBuilderDepositRequest_exists_ok
    {request : BuilderDepositRequest} {high : Nat}
    -- The registry of builders has room for one more 64-bit index.
    (size : (state.builders gloas).data.size < 2 ^ 64)
    -- A legacy deposit starts the exit of its new builder, whose epoch must fit.
    (delay : (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64)
    -- Each builder balance is at most `high`.
    (balances : ∀ builder ∈ (state.builders gloas).data, builder.balance.toNat ≤ high)
    -- The amount added to `high` stays below `2^64`.
    (room : high + request.amount.toNat < 2 ^ 64) :
    -- The deposit succeeds, with the state `after`.
    ∃ after, processBuilderDepositRequest config checks state gloas request = .ok after ∧
      -- The slot stays.
      after.slot = state.slot ∧
      -- The registry grows by at most one builder.
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size + 1 ∧
      -- Each builder balance after is at most `high` plus the amount.
      ∀ builder ∈ (after.builders gloas).data,
        builder.balance.toNat ≤ high + request.amount.toNat := by
  have unchanged : ∀ builder ∈ (state.builders gloas).data,
      builder.balance.toNat ≤ high + request.amount.toNat :=
    fun builder member => Nat.le_add_right_of_le (balances builder member)
  unfold processBuilderDepositRequest
  split
  · exact ⟨state, rfl, rfl, Nat.le_succ _, unchanged⟩
  unfold applyBuilderDepositRequest
  dsimp only
  split
  · -- A key that no builder has registers a builder.
    have le := getIndexForNewBuilder_le (state := state) (gloas := gloas)
    have small : getIndexForNewBuilder state gloas < 2 ^ 64 := by omega
    by_cases izar : .izar ≤ fork
    rotate_left
    · -- Before Izar the signature decides whether the key registers a builder.
      obtain ⟨verdict, verdictOk⟩ :=
        isValidBuilderDepositSignature_exists_ok config checks request
      simp only [izar, ↓reduceIte, verdictOk, bind, Except.bind]
      cases verdict
      · exact ⟨state, rfl, rfl, Nat.le_succ _, unchanged⟩
      · obtain ⟨added, addedOk, slot, -, grown, raised⟩ := addBuilderToRegistry_exists_ok
          (pubkey := request.pubkey) (version := PAYLOAD_BUILDER_VERSION)
          (address := credentialAddress request.withdrawalCredentials) (amount := request.amount)
          (slot := state.slot) (xmssPubkey := Validator.zeroKey) size balances
        exact ⟨added, addedOk, slot, grown, raised⟩
    simp only [izar, ↓reduceIte]
    obtain ⟨added, addedOk, slot, inside, grown, raised⟩ := addBuilderToRegistry_exists_ok
      (pubkey := requestPubkey (computeValidatorDepositPubkey request.pubkey.bytes
        request.withdrawalCredentials)) (version := PAYLOAD_BUILDER_VERSION)
      (address := credentialAddress request.withdrawalCredentials) (amount := request.amount)
      (slot := state.slot) (xmssPubkey := computeValidatorDepositPubkey request.pubkey.bytes
        request.withdrawalCredentials) size balances
    simp only [liftArith, ofNatChecked_of_lt small, Except.mapError, liftAccessor, addedOk, bind,
      Except.bind]
    split
    · -- A legacy deposit starts the exit of the new builder, which keeps its balance.
      have insideIndex :
          (getIndexForNewBuilder state gloas).toUInt64.toNat <
            (added.builders gloas).data.size := by
        rwa [toNat_toUInt64 small]
      rw [initiateBuilderExit_eq_ok_iff.mpr ⟨insideIndex,
        by simpa only [getCurrentEpoch, slot] using delay, rfl⟩]
      refine ⟨_, rfl, slot, by simpa [BeaconState.putBuilder] using grown,
        fun builder member => ?_⟩
      rcases mem_putBuilder member with rfl | old
      · exact raised (added.builders gloas).data[_] (Array.getElem_mem insideIndex)
      · exact raised builder old
    · exact ⟨added, rfl, slot, grown, raised⟩
  · -- A known key adds the amount to the balance of its builder.
    rename_i index _
    have small : index.val < 2 ^ 64 := Nat.lt_trans index.isLt size
    have fits : ((state.builders gloas).data[index]).balance.toNat + request.amount.toNat <
        2 ^ 64 := by
      have := balances _ (Array.getElem_mem index.isLt)
      simp only [Fin.getElem_fin]
      omega
    simp only [liftArith, ofNatChecked_of_lt small, Except.mapError, liftAccessor, bind,
      Except.bind]
    split
    · exact ⟨state, rfl, rfl, Nat.le_succ _, unchanged⟩
    have written : ∀ epoch : Epoch, ∀ builder ∈ ((state.putBuilder gloas index index.isLt
        { (state.builders gloas).data[index] with
          withdrawableEpoch := epoch
          balance := (state.builders gloas).data[index].balance + request.amount }).builders
            gloas).data, builder.balance.toNat ≤ high + request.amount.toNat := by
      intro epoch builder member
      rcases mem_putBuilder member with rfl | old
      · have := balances _ (Array.getElem_mem index.isLt)
        simp only [toNat_add_of_lt fits]
        simp only [Fin.getElem_fin]
        omega
      · exact unchanged builder old
    split
    · simp only [addChecked_of_lt delay, addChecked_of_lt fits, pure, Except.pure]
      exact ⟨_, rfl, rfl, by simp [BeaconState.putBuilder], written _⟩
    · simp only [addChecked_of_lt fits, pure, Except.pure]
      exact ⟨_, rfl, rfl, by simp [BeaconState.putBuilder], written _⟩

/-- A list of builder deposits succeeds when each balance has room for all of them. -/
theorem foldlM_processBuilderDepositRequest_exists_ok :
    -- A list of builder deposits, a state and a bound `high` on the balances.
    ∀ {requests : List BuilderDepositRequest} {state : BeaconState preset fork} {high : Nat},
      -- The registry of builders has room for one more builder per deposit, up to `2^64`.
      (state.builders gloas).data.size + requests.length ≤ 2 ^ 64 →
      -- The current epoch plus the builder withdrawability delay fits in 64 bits.
      (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 →
      -- Each builder balance is at most `high`.
      (∀ builder ∈ (state.builders gloas).data, builder.balance.toNat ≤ high) →
      -- The sum of all amounts added to `high` stays below `2^64`.
      high + (requests.map (·.amount.toNat)).sum < 2 ^ 64 →
      -- Processing the deposits in order succeeds.
      ∃ after, requests.foldlM (processBuilderDepositRequest config checks · gloas ·) state =
        .ok after
  | [], state, _, _, _, _, _ => ⟨state, rfl⟩
  | request :: rest, state, high, size, delay, balances, room => by
    simp only [List.length_cons, List.map_cons, List.sum_cons] at size room
    obtain ⟨next, nextOk, slot, grown, raised⟩ := processBuilderDepositRequest_exists_ok
      (config := config) (checks := checks) (request := request) (by omega) delay balances
      (by omega)
    obtain ⟨after, afterOk⟩ := foldlM_processBuilderDepositRequest_exists_ok
      (requests := rest) (state := next) (high := high + request.amount.toNat) (by omega)
      (by simpa only [getCurrentEpoch, slot] using delay) raised (by omega)
    exact ⟨after, by rw [List.foldlM_cons, nextOk]; exact afterOk⟩

/-! ## Exits of builders -/

/-- A builder exit request succeeds when what each builder owes fits 64 bits. -/
theorem processBuilderExitRequest_exists_ok {request : BuilderExitRequest}
    (size : (state.builders gloas).data.size < 2 ^ 64)
    (delay : (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64)
    (owed : ∀ index, pendingBuilderTotal state gloas index < 2 ^ 64) :
    ∃ after, processBuilderExitRequest config state gloas request = .ok after := by
  unfold processBuilderExitRequest
  split
  · exact ⟨state, rfl⟩
  split
  · rename_i index _
    have small : index.val < 2 ^ 64 := Nat.lt_trans index.isLt size
    have inside : index.val.toUInt64.toNat < (state.builders gloas).data.size := by
      rw [toNat_toUInt64 small]
      exact index.isLt
    have found : getBuilder state gloas index.val.toUInt64 =
        .ok (state.builders gloas).data[index.val.toUInt64.toNat] :=
      getBuilder_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)
    obtain ⟨amount, amountOk⟩ : ∃ amount,
        getPendingBalanceToWithdrawForBuilder state gloas index.val.toUInt64 = .ok amount :=
      ⟨(pendingBuilderTotal state gloas index.val.toUInt64).toUInt64,
        getPendingBalanceToWithdrawForBuilder_ok_iff.mpr
          ⟨owed _, toNat_toUInt64 (owed _)⟩⟩
    have exited := (initiateBuilderExit_eq_ok_iff (config := config)).mpr ⟨inside, delay, rfl⟩
    simp only [liftArith, ofNatChecked_of_lt small, Except.mapError, liftAccessor,
      isActiveBuilder, found, amountOk, exited, bind, Except.bind, pure, Except.pure]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  · exact ⟨state, rfl⟩

/-- A list of builder exit requests succeeds when what each builder owes fits 64 bits. -/
theorem foldlM_processBuilderExitRequest_exists_ok :
    ∀ {requests : List BuilderExitRequest} {state : BeaconState preset fork},
      (state.builders gloas).data.size < 2 ^ 64 →
      (getCurrentEpoch state).toNat + config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 →
      (∀ index, pendingBuilderTotal state gloas index < 2 ^ 64) →
      ∃ after, requests.foldlM (processBuilderExitRequest config · gloas ·) state = .ok after
  | [], state, _, _, _ => ⟨state, rfl⟩
  | request :: rest, state, size, delay, owed => by
    obtain ⟨next, nextOk⟩ := processBuilderExitRequest_exists_ok (config := config)
      (request := request) size delay owed
    have sameSize : (next.builders gloas).data.size = (state.builders gloas).data.size := by
      rcases processBuilderExitRequest_cases nextOk with rfl | ⟨_, _, _, _, _, exited⟩
      · rfl
      · obtain ⟨_, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp exited
        simp [BeaconState.putBuilder]
    obtain ⟨builders, rfl⟩ := processBuilderExitRequest_builders nextOk
    obtain ⟨after, afterOk⟩ := foldlM_processBuilderExitRequest_exists_ok (requests := rest)
      (state := { state with builders }) (by rw [sameSize]; exact size) delay owed
    exact ⟨after, by rw [List.foldlM_cons, nextOk]; exact afterOk⟩

/-! ## Deposits of validators, and the payment of the parent -/

/-- From Gloas a deposit request succeeds: the queue of pending deposits has no limit. -/
theorem processDepositRequest_exists_ok (gloas : .glamsterdam ≤ fork) (electra : .pectra ≤ fork)
    (state : BeaconState preset fork) (request : DepositRequest) :
    ∃ after, processDepositRequest state electra request = .ok after := by
  unfold processDepositRequest
  split
  · exact ⟨state, rfl⟩
  · simp [liftAccessor, addPendingDeposit, appendWithinLimit, Serialization.Ssz.forkLimit,
      Serialization.Ssz.withinBound, gloas, bind, Except.bind, pure,
      Except.pure, Except.mapError]

/-- From Gloas a list of deposit requests succeeds. -/
theorem foldlM_processDepositRequest_exists_ok (gloas : .glamsterdam ≤ fork)
    (electra : .pectra ≤ fork) :
    ∀ (requests : List DepositRequest) (state : BeaconState preset fork),
      ∃ after, requests.foldlM (processDepositRequest · electra ·) state = .ok after
  | [], state => ⟨state, rfl⟩
  | request :: rest, state => by
    obtain ⟨next, nextOk⟩ := processDepositRequest_exists_ok gloas electra state request
    obtain ⟨after, afterOk⟩ := foldlM_processDepositRequest_exists_ok gloas electra rest next
    exact ⟨after, by rw [List.foldlM_cons, nextOk]; exact afterOk⟩

/-- The payment of the parent's builder succeeds when an epoch has a slot. -/
theorem settleParentPayment_exists_ok (slots : preset.SLOTS_PER_EPOCH ≠ 0) :
    ∃ after, settleParentPayment state gloas = .ok after := by
  unfold settleParentPayment
  split
  · rename_i position located
    have lt := toNat_mod_lt (i := state.latestBlockHeader.slot) slots
    -- The position is below twice the slots of an epoch.
    have inRange : position.toNat < 2 * preset.SLOTS_PER_EPOCH.toNat := by
      unfold parentPaymentPosition slotPaymentPosition at located
      dsimp only at located
      split at located
      · cases located
        rw [UInt64.toNat_add]
        omega
      · split at located
        · cases located
          omega
        · cases located
    simp only [settleBuilderPayment, inRange, ↓reduceDIte, liftAccessor, Except.mapError]
    exact ⟨_, rfl⟩
  · dsimp only
    split <;> exact ⟨_, rfl⟩

/-- The value that the payment of an old parent adds to what a builder owes.

A parent older than the previous epoch has no pending payment left.

The parent payload then queues the value of its bid, for the builder that made it. -/
def lateParentValue (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) : Nat :=
  let bid := state.latestExecutionPayloadBid gloas
  if parentPaymentPosition state = none ∧ bid.builderIndex = index then bid.value.toNat else 0

/-- The reserve for the latest bid covers what the payment of an old parent adds. -/
theorem lateParentValue_le (index : BuilderIndex) :
    lateParentValue state gloas index ≤ lateBidValue state gloas index := by
  unfold lateParentValue lateBidValue latePaymentOpen
  dsimp only
  split
  · rename_i late
    simp [late.1, late.2]
  · exact Nat.zero_le _

/-- The payment of the parent adds at most the value of an old parent to what a builder owes. -/
theorem pendingBuilderTotal_settleParentPayment_le
    (computed : settleParentPayment state gloas = .ok after) (index : BuilderIndex) :
    pendingBuilderTotal after gloas index ≤
      pendingBuilderTotal state gloas index + lateParentValue state gloas index := by
  unfold settleParentPayment at computed
  split at computed
  · rw [pendingBuilderTotal_settleBuilderPayment (liftAccessor_ok.mp computed)]
    exact Nat.le_add_right _ _
  · rename_i found
    dsimp only at computed
    split at computed
    · cases computed
      simp only [pendingBuilderTotal, lateParentValue, found, true_and, Array.toList_push,
        owedBy_append]
      split <;> simp_all [owedBy]
      omega
    · cases computed
      exact Nat.le_add_right _ _

end EthLib.Consensus
