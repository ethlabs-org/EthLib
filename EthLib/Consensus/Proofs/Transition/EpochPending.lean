module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Transition.EpochPending

/-!
# Proofs: the pending deposits of an epoch

A pass reads a prefix of the queue, applies some of it in order, and postpones the others.

A pass postpones exactly the deposits it reads whose validator exits and is not withdrawn:

- The validator is the first with the key of the deposit, at the start of the pass.
- It exits when its exit epoch is before the far future.
- It is withdrawn when its withdrawable epoch is before the next epoch.

The step keeps one balance for each validator.

It never raises the balances plus the amounts in the queue.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A pass that starts within the churn available credits no more than that churn inside it. -/
theorem passPendingDeposits_processed_le {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits applyOne = .ok pass →
      processed ≤ available → pass.1.processed ≤ available
  | [], _, _, _, _, _, computed, within => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact within
  | deposit :: rest, state, processed, count, postponed, pass, computed, within => by
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
      exact within
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      split at computed
      · cases computed
      cases computed
      exact passPendingDeposits_processed_le (deposits := rest) ‹_› within
    split at computed
    · split at computed
      · cases computed
      cases computed
      exact passPendingDeposits_processed_le (deposits := rest) ‹_› within
    split at computed
    · cases computed
    split at computed
    · cases computed
      exact within
    rename_i fits
    split at computed
    · cases computed
    split at computed
    · cases computed
    cases computed
    exact passPendingDeposits_processed_le (deposits := rest) ‹_›
      (UInt64.not_lt.mp fits)

/-- A validator appended to a registry below `2^64` keeps the two tests of each deposit target.

A deposit may reach the new validator only when it reached no validator before.

Then the new validator must neither exit nor be withdrawable, or must not match the deposit. -/
private theorem depositTargetStatus_push {s t : BeaconState preset fork} {v : Validator}
    (pushed : t.validators.data = s.validators.data.push v)
    (small : s.validators.data.size < 2 ^ 64) (nextEpoch : Epoch)
    (pubkey : Cryptography.Bls.BLSPubkey) (withdrawalCredentials : Bytes32)
    (fresh : depositTargetPosition s pubkey withdrawalCredentials = none →
      v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH ∨
        (v.pubkey == validatorDepositRecordPubkey fork pubkey withdrawalCredentials) = false) :
    depositTargetStatus t nextEpoch pubkey withdrawalCredentials =
      depositTargetStatus s nextEpoch pubkey withdrawalCredentials := by
  unfold depositTargetStatus depositTargetPosition at *
  simp only [getValidator, pushed, Array.findIdx?_push]
  cases found : s.validators.data.findIdx?
      (·.pubkey == validatorDepositRecordPubkey fork pubkey withdrawalCredentials) with
  | some position =>
    -- The validator found before keeps its position, below the new one.
    obtain ⟨below, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    simp only [Option.some_or, bind, Except.bind]
    cases converted : liftArith (ofNatChecked position) with
    | error _ => rfl
    | ok index =>
      simp only [getElem?_toNat_eq_of_ofNatChecked (mapError_ok_iff.mp converted),
        Array.getElem?_push_lt below, Array.getElem?_eq_getElem below]
  | none =>
    simp only [Option.none_or]
    rcases fresh found with ⟨exitFar, withdrawableFar⟩ | other
    · -- No epoch passes the far future, so the new validator neither exits nor is withdrawn.
      have far : ¬FAR_FUTURE_EPOCH < nextEpoch := by
        rw [UInt64.lt_iff_toNat_lt]
        have := nextEpoch.toNat_lt
        have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        omega
      by_cases key : (v.pubkey == validatorDepositRecordPubkey fork pubkey withdrawalCredentials)
          = true
      · simp [key, far, exitFar, withdrawableFar, ofNatChecked_of_lt small, liftArith,
          Except.mapError, bind, Except.bind, pure, Except.pure, Nat.mod_eq_of_lt small]
      · simp [key]
    · simp [other]

/-- A deposit keeps, at each epoch and target, the two tests of the validator that it reaches.

They ask whether it exits and whether it is withdrawn.

A new validator neither exits nor is withdrawn, as for a deposit that reaches no validator.

From Izar a new validator may exit at once (9b46ad6ce `apply_pending_deposit`).

So the tests of a target may change only from Izar, when the target reached no validator.

Its record key is then the record key of the deposit, the key of the new validator. -/
theorem depositTargetStatus_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (nextEpoch : Epoch) (pubkey : Cryptography.Bls.BLSPubkey) (withdrawalCredentials : Bytes32) :
    depositTargetStatus after nextEpoch pubkey withdrawalCredentials =
        depositTargetStatus state nextEpoch pubkey withdrawalCredentials ∨
      (.izar ≤ fork ∧ depositTargetPosition state pubkey withdrawalCredentials = none ∧
        validatorDepositRecordPubkey fork pubkey withdrawalCredentials =
          validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials) := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨-, added, addedOk, same | ⟨index, validator, withdrawable, pq, position, read, -, written⟩⟩
  · exact .inl rfl
  · exact .inl (by simp only [depositTargetStatus, depositTargetPosition, getValidator,
      increaseBalance_validators raised])
  · -- The new validator neither exits nor is withdrawn.
    subst same
    exact .inl (depositTargetStatus_push (addValidatorToRegistry_validators_eq_push addedOk)
      (addValidatorToRegistry_size_lt addedOk) nextEpoch pubkey withdrawalCredentials
      fun _ => .inl ⟨rfl, rfl⟩)
  · -- The validator that exits at once is new, so a target that reached a validator keeps it.
    by_cases found : depositTargetPosition state pubkey withdrawalCredentials = none
    · by_cases key : validatorDepositRecordPubkey fork pubkey withdrawalCredentials =
          validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials
      · exact .inr ⟨pq, found, key⟩
      -- The target reaches no validator before, and the new validator holds another key.
      refine .inl (depositTargetStatus_push (exitAtOnce_spec addedOk position read written).1
        (addValidatorToRegistry_size_lt addedOk) nextEpoch pubkey withdrawalCredentials
        fun _ => .inr ?_)
      change (validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials ==
        validatorDepositRecordPubkey fork pubkey withdrawalCredentials) = false
      exact beq_eq_false_iff_ne.mpr (Ne.symm key)
    exact .inl (depositTargetStatus_push (exitAtOnce_spec addedOk position read written).1
      (addValidatorToRegistry_size_lt addedOk) nextEpoch pubkey withdrawalCredentials
      fun none => absurd none found)

/-- Before Izar, a deposit keeps the two tests of the validator with each key, at each epoch. -/
theorem depositTargetStatus_applyPendingDeposit_of_lt_pq {deposit : PendingDeposit}
    (before : fork < .izar)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    depositTargetStatus after = depositTargetStatus state := by
  funext nextEpoch pubkey withdrawalCredentials
  rcases depositTargetStatus_applyPendingDeposit computed nextEpoch pubkey withdrawalCredentials
    with same | ⟨pq, -, -⟩
  · exact same
  · exact absurd pq (Nat.not_le_of_lt before)

/-- The status of a deposit target never fails on an index.

The validator found with the record key is the one that the read at its converted index finds. -/
theorem depositTargetStatus_ne_indexOutOfRange (state : BeaconState preset fork)
    (nextEpoch : Epoch) (pubkey : Cryptography.Bls.BLSPubkey) (withdrawalCredentials : Bytes32)
    (index : ValidatorIndex) :
    depositTargetStatus state nextEpoch pubkey withdrawalCredentials ≠
      .error (.indexOutOfRange index) := by
  unfold depositTargetStatus depositTargetPosition getValidator
  split
  · rename_i position found
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    cases converted : ofNatChecked position with
    | error _ => simp [liftArith, Except.mapError, bind, Except.bind]
    | ok checked =>
      simp [liftArith, Except.mapError, bind, Except.bind,
        getElem?_toNat_eq_of_ofNatChecked converted, Array.getElem?_eq_getElem inside, pure,
        Except.pure]
  · simp [pure, Except.pure]

/-- In a registry of fewer than `2^64` validators, the two tests read the first with the record key.

It exits when its exit epoch is below `2^64 - 1`, the far future.

It is withdrawn when its withdrawable epoch is below the next epoch.

A record key that no validator has gives two false tests.

The Phase 0 beacon chain specification sets the far future epoch, §Constants, Misc. -/
theorem depositTargetStatus_eq {state : BeaconState preset fork} {nextEpoch : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32}
    (small : state.validators.data.size < 2 ^ 64) :
    depositTargetStatus state nextEpoch pubkey withdrawalCredentials =
      .ok (match state.validators.data.find?
          (·.pubkey == validatorDepositRecordPubkey fork pubkey withdrawalCredentials) with
        | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
            decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
        | none => (false, false)) := by
  rw [Array.find?_eq_bind_findIdx?_getElem?]
  unfold depositTargetStatus depositTargetPosition getValidator
  cases found : state.validators.data.findIdx?
      (·.pubkey == validatorDepositRecordPubkey fork pubkey withdrawalCredentials) with
  | none => rfl
  | some position =>
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have converted := ofNatChecked_of_lt (Nat.lt_trans inside small)
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    simp only [liftArith, converted, Except.mapError, bind, Except.bind,
      getElem?_toNat_eq_of_ofNatChecked converted, Array.getElem?_eq_getElem inside,
      Option.bind_some, pure, Except.pure, UInt64.lt_iff_toNat_lt, far]

/-- A status that succeeds is the two tests on the first validator with the record key.

It exits when its exit epoch is below `2^64 - 1`, the far future.

It is withdrawn when its withdrawable epoch is below the next epoch.

A record key that no validator has gives two false tests.

The Phase 0 beacon chain specification sets the far future epoch, §Constants, Misc. -/
theorem depositTargetStatus_of_ok {state : BeaconState preset fork} {nextEpoch : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32}
    {status : Bool × Bool}
    (ok : depositTargetStatus state nextEpoch pubkey withdrawalCredentials = .ok status) :
    status = (match state.validators.data.find?
          (·.pubkey == validatorDepositRecordPubkey fork pubkey withdrawalCredentials) with
        | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
            decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
        | none => (false, false)) := by
  rw [Array.find?_eq_bind_findIdx?_getElem?]
  unfold depositTargetStatus depositTargetPosition getValidator at ok
  cases found : state.validators.data.findIdx?
      (·.pubkey == validatorDepositRecordPubkey fork pubkey withdrawalCredentials) with
  | none =>
    rw [found] at ok
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    simp [ok]
  | some position =>
    rw [found] at ok
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    by_cases small : position < 2 ^ 64
    · have converted := ofNatChecked_of_lt small
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      simp only [liftArith, converted, Except.mapError, bind, Except.bind,
        getElem?_toNat_eq_of_ofNatChecked converted, Array.getElem?_eq_getElem inside,
        Option.bind_some, pure, Except.pure, UInt64.lt_iff_toNat_lt, far,
        Except.ok.injEq] at ok ⊢
      exact ok.symm
    · exfalso
      cases converted : ofNatChecked position with
      | error _ => simp [liftArith, converted, Except.mapError, bind, Except.bind] at ok
      | ok _ => exact small (ofNatChecked_ok_iff.mp converted).1

theorem processPendingDeposits_pass_writes
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pass applies each deposit with `applyOne`.
    {applyOne}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    -- Some values, a pass, a new queue and the churn carried witness the step.
    ∃ nextEpoch churn available finalizedSlot pass pending carried,
      -- The pass reads the next epoch and the churn available.
      liftArith (addChecked (getCurrentEpoch state) 1) = .ok nextEpoch ∧
      -- The churn of deposits is `churn`, which from Gloas is the churn of activations alone.
      depositChurnLimitAtFork config state = .ok churn ∧
      -- The churn available is the churn left from the last epoch and the churn of deposits.
      liftArith (addChecked (state.depositBalanceToConsume electra) churn) = .ok available ∧
      -- The pass stops at a deposit that waits for the first slot of the finalized epoch.
      liftArith (computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch) =
        .ok finalizedSlot ∧
      -- The pass over the whole queue, with nothing processed yet, gives `pass`.
      passPendingDeposits config checks (depositWaits state finalizedSlot) nextEpoch available
          state 0 0 #[] (state.pendingDeposits electra).data.toList applyOne = .ok pass ∧
        -- The state `after` is that of the pass, with the queue `pending` and the churn `carried`.
        after = { pass.1.state with
          pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => carried } ∧
        -- The queue holds the deposits that the pass did not reach, then those it postponed.
        pending.data = pass.1.rest.toArray ++ pass.1.postponed ∧
        -- The churn `carried` goes to the next epoch.
        carried.toNat =
          -- If the pass records that it reached the churn, the churn it did not use carries over.
          if pass.1.churnReached then available.toNat - pass.1.processed.toNat
          -- Otherwise none carries over to the next epoch.
          else 0 := by
  unfold processPendingDeposits at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' (split at computed <;> try cases computed)
  all_goals refine ⟨_, _, _, _, _, _, _, liftAccessor_ok.mp ‹_›, liftAccessor_ok.mp ‹_›,
    liftAccessor_ok.mp ‹_›, liftAccessor_ok.mp ‹_›, ‹_›, rfl, rfl, ?_⟩
  -- With the churn reached, the step subtracts the churn used, and else it carries none.
  · rename_i reached _ _ subtracted
    rw [ite_eq_left_of_eq_true _ _ (eq_true reached)]
    exact (subChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp subtracted))).2
  · rename_i unreached
    rw [ite_eq_right_of_eq_false _ _ (eq_false unreached)]
    rfl

/-- The pending deposits of an epoch end with a pass over the queue from its front. -/
theorem processPendingDeposits_pass
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- Some values and a pass witness the step.
    ∃ nextEpoch churn available finalizedSlot pass,
      -- The pass reads the next epoch.
      liftArith (addChecked (getCurrentEpoch state) 1) = .ok nextEpoch ∧
      -- The churn of deposits is `churn`, which from Gloas is the churn of activations alone.
      depositChurnLimitAtFork config state = .ok churn ∧
      -- The churn available is the churn left from the last epoch and the churn of deposits.
      liftArith (addChecked (state.depositBalanceToConsume electra) churn) = .ok available ∧
      -- A deposit waits while its slot is after the first slot of the finalized epoch.
      liftArith (computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch) =
        .ok finalizedSlot ∧
      -- The pass over the whole queue, with nothing processed yet, gives `pass`.
      passPendingDeposits config checks (depositWaits state finalizedSlot) nextEpoch available
          state 0 0 #[] (state.pendingDeposits electra).data.toList = .ok pass ∧
        -- The registry and the balances are those of the pass.
        after.validators = pass.1.state.validators ∧ after.balances = pass.1.state.balances ∧
        -- The queue holds the deposits that the pass did not reach, then those it postponed.
        (after.pendingDeposits electra).data = pass.1.rest.toArray ++ pass.1.postponed ∧
        -- The balance left to consume of `after` goes to the next epoch.
        (after.depositBalanceToConsume electra).toNat =
          -- If the pass records that it reached the churn, the churn it did not use carries over.
          if pass.1.churnReached then available.toNat - pass.1.processed.toNat
          -- Otherwise none carries over to the next epoch.
          else 0 := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, _, _, next, rate, budget, finalized,
    passed, rfl, pending, carried⟩ := processPendingDeposits_pass_writes computed
  exact ⟨nextEpoch, churn, available, finalizedSlot, pass, next, rate, budget, finalized,
    passed, rfl, rfl, pending, carried⟩

/-- Within the limit, ready deposits to exiting, unwithdrawn validators are postponed. -/
private theorem passPendingDeposits_prepend_exiting
    -- The stop test `stop`, the next epoch `nextEpoch` and the churn `available` of the pass.
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    -- The count `count`, the postponed deposits `postponed`, and the deposits `lead` then `tail`.
    {count : Nat} {postponed : Array PendingDeposit} {lead tail : List PendingDeposit}
    {pass : PendingDepositsPass preset fork}
    -- The stop test is false for each deposit of `lead`.
    (targets : ∀ d ∈ lead, stop d = false ∧
      -- Each deposit of `lead` reaches a validator that exits and is not withdrawn.
      depositTargetStatus state nextEpoch d.pubkey d.withdrawalCredentials = .ok (true, false))
    -- The count plus the length of `lead` is within the limit of pending deposits per epoch.
    (within : count + lead.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The pass over `tail`, with `lead` postponed and counted, gives `pass`.
    (suffix : (passPendingDeposits config checks stop nextEpoch available state 0
      (count + lead.length) (postponed ++ lead.toArray) tail).toOption.map Subtype.val =
        some pass) :
    -- The pass over `lead` then `tail` gives `pass` too.
    (passPendingDeposits config checks stop nextEpoch available state 0 count postponed
      (lead ++ tail)).toOption.map Subtype.val = some pass := by
  induction lead generalizing count postponed with
  | nil =>
    have emptyRight : postponed ++ ([] : List PendingDeposit).toArray = postponed :=
      Array.append_empty
    rw [emptyRight] at suffix
    simpa only [List.length_nil, Nat.add_zero, List.nil_append] using suffix
  | cons deposit lead ih =>
    obtain ⟨ready, target⟩ := targets deposit (List.mem_cons_self ..)
    have nextCount : count + (deposit :: lead).length = count + 1 + lead.length := by
      simp only [List.length_cons]
      omega
    have pushed : postponed ++ (deposit :: lead).toArray =
        postponed.push deposit ++ lead.toArray := by
      apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push]
      simp
    rw [nextCount] at within
    rw [nextCount, pushed] at suffix
    have below : count < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by omega
    have continued := ih (count := count + 1) (postponed := postponed.push deposit)
      (fun d hd => targets d (List.mem_cons_of_mem deposit hd)) within suffix
    obtain ⟨_, value, agrees⟩ := Option.map_eq_some_iff.mp continued
    have readSuffix := toOption_eq_some value
    change (passPendingDeposits config checks stop nextEpoch available state 0 count postponed
      (deposit :: (lead ++ tail))).toOption.map Subtype.val = some pass
    unfold passPendingDeposits
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by simp [ready, Nat.not_le.mpr below])]
    simp [liftAccessor, Except.mapError, target, readSuffix, agrees, Except.toOption]

/-- A deposit beyond the churn stops the pass after a postponed prefix shorter than the limit. -/
theorem processPendingDeposits_carries_available_of_exiting_prefix_below_limit
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {lead tail : List PendingDeposit} {deposit : PendingDeposit}
    {finalizedSlot : Slot} {churn available : Gwei}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The queue is the prefix `lead`, then `deposit`, then `tail`.
    (queue : (state.pendingDeposits electra).data.toList = lead ++ deposit :: tail)
    -- The prefix is shorter than the limit of pending deposits per epoch.
    (below : lead.length < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- Each deposit of the prefix does not wait, and its validator exits and is not withdrawn.
    (exiting : ∀ d ∈ lead, depositWaits state finalizedSlot d = false ∧
      depositTargetStatus state (getCurrentEpoch state + 1) d.pubkey d.withdrawalCredentials =
        .ok (true, false))
    -- The next deposit does not wait.
    (ready : depositWaits state finalizedSlot deposit = false)
    -- The deposit reaches no validator, or one that neither exits nor is withdrawn.
    (active : depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey
      deposit.withdrawalCredentials = .ok (false, false))
    -- The churn of deposits is `churn`.
    (rate : depositChurnLimitAtFork config state = .ok churn)
    -- The churn available is the churn left from the last epoch plus `churn`.
    (budget : addChecked (state.depositBalanceToConsume electra) churn = .ok available)
    -- The churn available is less than the amount of `deposit`.
    (exceeds : available < deposit.amount) :
    -- Some queue `pending` is the queue after the epoch.
    ∃ pending,
      -- The epoch credits nothing: only the queue and the churn carried over change.
      after = { state with
        -- The queue becomes `pending`, and all the churn available carries over.
        pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => available } ∧
      -- The epoch moves the prefix behind the rest of the queue.
      pending.data = (deposit :: tail).toArray ++ lead.toArray := by
  obtain ⟨nextEpoch, readChurn, readAvailable, readSlot, pass, pending, carried, next, readRate,
    readBudget, finalized, passed, shape, queued, carriedEq⟩ :=
    processPendingDeposits_pass_writes computed
  -- The values that the step reads are those of the hypotheses.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at next
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (next.2.trans (toNat_add_of_lt next.1).symm)
  obtain rfl : finalizedSlot = readSlot :=
    Except.ok.inj (start.symm.trans (mapError_ok_iff.mp finalized))
  obtain rfl : churn = readChurn := Except.ok.inj (rate.symm.trans readRate)
  obtain rfl : available = readAvailable :=
    Except.ok.inj (budget.symm.trans (mapError_ok_iff.mp readBudget))
  have stopped : (passPendingDeposits config checks (depositWaits state finalizedSlot)
      (getCurrentEpoch state + 1) available state 0 lead.length lead.toArray
        (deposit :: tail)).toOption.map Subtype.val =
        some ⟨state, deposit :: tail, lead.toArray, 0, true⟩ := by
    unfold passPendingDeposits
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by simp [ready, Nat.not_le.mpr below])]
    simp [liftAccessor, liftArith, Except.mapError, active, addChecked_zero_left, exceeds,
      Except.toOption]
  have known := passPendingDeposits_prepend_exiting (config := config) (checks := checks)
    (available := available) (tail := deposit :: tail)
    (count := 0) (postponed := #[]) (pass := ⟨state, deposit :: tail, lead.toArray, 0, true⟩)
    exiting (by simpa using Nat.le_of_lt below)
    (by
      rw [show #[] ++ lead.toArray = lead.toArray from Array.empty_append, Nat.zero_add]
      exact stopped)
  have readPass := congrArg (fun e => e.toOption.map Subtype.val) passed
  have sameQueue := congrArg (fun deposits => (passPendingDeposits config checks
    (depositWaits state finalizedSlot) (getCurrentEpoch state + 1) available state 0 0 #[]
      deposits).toOption.map Subtype.val) queue
  have same := Option.some.inj (readPass.symm.trans (sameQueue.trans known))
  have all : carried = available := UInt64.toNat_inj.mp (by simpa [same] using carriedEq)
  exact ⟨pending, by rw [shape, same, all], by rw [queued, same]⟩

/-- After exactly the per-epoch limit of postponed deposits, the epoch credits nothing. -/
theorem processPendingDeposits_carries_zero_of_exiting_prefix_at_limit
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {lead tail : List PendingDeposit} {finalizedSlot : Slot}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The queue is the prefix `lead`, then `tail`.
    (queue : (state.pendingDeposits electra).data.toList = lead ++ tail)
    -- The prefix holds exactly the limit of pending deposits per epoch.
    (limit : lead.length = preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- Each deposit of the prefix does not wait, and its validator exits and is not withdrawn.
    (exiting : ∀ d ∈ lead, depositWaits state finalizedSlot d = false ∧
      depositTargetStatus state (getCurrentEpoch state + 1) d.pubkey d.withdrawalCredentials =
        .ok (true, false)) :
    -- Some queue `pending` is the queue after the epoch.
    ∃ pending,
      -- The epoch credits nothing: only the queue and the churn carried over change.
      after = { state with
        -- The queue becomes `pending`, and no churn carries over.
        pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => 0 } ∧
      -- The epoch moves the prefix behind the rest of the queue.
      pending.data = tail.toArray ++ lead.toArray := by
  obtain ⟨nextEpoch, _, available, readSlot, pass, pending, carried, next, _, _, finalized,
    passed, shape, queued, carriedEq⟩ := processPendingDeposits_pass_writes computed
  -- The values that the step reads are those of the hypotheses.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at next
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (next.2.trans (toNat_add_of_lt next.1).symm)
  obtain rfl : finalizedSlot = readSlot :=
    Except.ok.inj (start.symm.trans (mapError_ok_iff.mp finalized))
  -- The pass postpones the whole prefix, then stops at the limit or at the end of the queue.
  have stopped : (passPendingDeposits config checks (depositWaits state finalizedSlot)
      (getCurrentEpoch state + 1) available state 0 lead.length lead.toArray tail).toOption.map
        Subtype.val = some ⟨state, tail, lead.toArray, 0, false⟩ := by
    cases tail with
    | nil => rfl
    | cons _ _ =>
      unfold passPendingDeposits
      simp only [bind, Except.bind, pure, Except.pure]
      rw [ite_eq_left (by simp [limit])]
      rfl
  have known := passPendingDeposits_prepend_exiting (config := config) (checks := checks)
    (available := available) (tail := tail) (count := 0) (postponed := #[])
    (pass := ⟨state, tail, lead.toArray, 0, false⟩) exiting (by omega)
    (by
      rw [show #[] ++ lead.toArray = lead.toArray from Array.empty_append, Nat.zero_add]
      exact stopped)
  have readPass := congrArg (fun e => e.toOption.map Subtype.val) passed
  have sameQueue := congrArg (fun deposits => (passPendingDeposits config checks
    (depositWaits state finalizedSlot) (getCurrentEpoch state + 1) available state 0 0 #[]
      deposits).toOption.map Subtype.val) queue
  have same := Option.some.inj (readPass.symm.trans (sameQueue.trans known))
  have none : carried = 0 := UInt64.toNat_inj.mp (by simpa [same] using carriedEq)
  exact ⟨pending, by rw [shape, same, none], by rw [queued, same]⟩

/-- The pending deposits of an epoch leave a queue at most as long as before. -/
theorem processPendingDeposits_size_le {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    (after.pendingDeposits electra).data.size ≤ (state.pendingDeposits electra).data.size := by
  obtain ⟨_, _, _, _, pass, _, _, _, _, passed, _, _, queue, _⟩ :=
    processPendingDeposits_pass computed
  have fits := pass.2
  simp only [Array.size_empty, Nat.add_zero, Array.length_toList] at fits
  rw [queue, Array.size_append, List.size_toArray]
  exact fits

/-- A found pair of tests is two false tests exactly when neither test holds. -/
private theorem some_beq_false_false {status : Bool × Bool} :
    (some status == some (false, false)) = (!status.1 && !status.2) := by
  cases status with
  | mk exited withdrawn => cases exited <;> cases withdrawn <;> rfl

/-- A found pair of tests is a true test then a false test exactly when only the first holds. -/
private theorem some_beq_true_false {status : Bool × Bool} :
    (some status == some (true, false)) = (status.1 && !status.2) := by
  cases status with
  | mk exited withdrawn => cases exited <;> cases withdrawn <;> rfl

/-- A deposit that reaches no validator reads as neither exiting nor withdrawn. -/
theorem depositTargetStatus_of_not_mem {state : BeaconState preset fork} {nextEpoch : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32}
    (unknown : depositTargetPosition state pubkey withdrawalCredentials = none) :
    depositTargetStatus state nextEpoch pubkey withdrawalCredentials = .ok (false, false) := by
  simp [depositTargetStatus, unknown, pure, Except.pure]

/-- A deposit target that reaches no validator after a deposit reached none before it.

The deposit keeps every validator. -/
theorem depositTargetPosition_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32}
    (unknown : depositTargetPosition after pubkey withdrawalCredentials = none) :
    depositTargetPosition state pubkey withdrawalCredentials = none := by
  unfold depositTargetPosition at unknown ⊢
  exact Array.findIdx?_eq_none_iff.mpr fun validator member =>
    Array.findIdx?_eq_none_iff.mp unknown validator
      ((applyPendingDeposit_validators_size_le_and_mem computed).2 validator member)

/-- A deposit keeps every key of the registry. -/
theorem validatorKeys_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    {pubkey : Cryptography.Bls.BLSPubkey} (known : pubkey ∈ validatorKeys state) :
    pubkey ∈ validatorKeys after := by
  simp only [validatorKeys, List.mem_map, Array.mem_toList_iff] at known ⊢
  obtain ⟨v, member, rfl⟩ := known
  exact ⟨v, (applyPendingDeposit_validators_size_le_and_mem computed).2 v member, rfl⟩

/-- The deposits of `read` whose status in `statuses` passes a test, in order. -/
def selectByStatus (test : Bool × Bool → Bool) (read : List PendingDeposit)
    (statuses : List (Bool × Bool)) : List PendingDeposit :=
  (read.zip statuses).filterMap fun (deposit, status) =>
    if test status then some deposit else none

@[simp] theorem selectByStatus_nil {test : Bool × Bool → Bool}
    {statuses : List (Bool × Bool)} : selectByStatus test [] statuses = [] := rfl

@[simp] theorem selectByStatus_cons {test : Bool × Bool → Bool} {deposit : PendingDeposit}
    {read : List PendingDeposit} {status : Bool × Bool} {statuses : List (Bool × Bool)} :
    selectByStatus test (deposit :: read) (status :: statuses) =
      if test status then deposit :: selectByStatus test read statuses
      else selectByStatus test read statuses := by
  by_cases passes : test status <;> simp [selectByStatus, passes]

/-- A selection by status is a filter by any test that agrees with it on each deposit. -/
theorem selectByStatus_eq_filter {test : Bool × Bool → Bool} {g : PendingDeposit → Bool} :
    ∀ {read : List PendingDeposit} {statuses : List (Bool × Bool)},
      statuses.length = read.length → (∀ p ∈ read.zip statuses, g p.1 = test p.2) →
        selectByStatus test read statuses = read.filter g
  | [], _, _, _ => rfl
  | _ :: _, [], length, _ => by simp at length
  | deposit :: read, status :: statuses, length, each => by
    have head := each (deposit, status) (by simp)
    have rest := selectByStatus_eq_filter (g := g) (test := test) (read := read)
      (statuses := statuses) (by simpa using length)
      (fun p member => each p (List.mem_cons_of_mem _ member))
    simp only [selectByStatus_cons, List.filter_cons, head, rest]

/-- What a pass does with `read`, the deposits that it reads.

They are a prefix of its deposits, at most what the limit per epoch still allows.

It applies `applied` in order, and postpones `moved` in order, and the two make up `read`.

It reads no deposit for which `stop` is true.

The churn that it uses grows by the amount of each deposit it reads that takes churn.

`moved` holds exactly the deposits of `read` whose validator exits and is not withdrawn.

`applied` holds the others.

`statuses` holds the two tests of each deposit read, where the pass reads them. -/
structure PassPendingDepositsFacts (config : Config) (checks : SignatureChecks)
    (stop : PendingDeposit → Bool) (nextEpoch : Epoch) (available : Gwei)
    (state : BeaconState preset fork) (processed : Gwei) (count : Nat)
    (postponed : Array PendingDeposit) (deposits : List PendingDeposit)
    (pass : PendingDepositsPass preset fork) (read applied moved : List PendingDeposit)
    (statuses : List (Bool × Bool)) : Prop where
  -- The deposits read are a prefix of the deposits of the pass.
  split : deposits = read ++ pass.rest
  pushed : pass.postponed.toList = postponed.toList ++ moved
  -- The deposits read are at most what the limit per epoch still allows.
  bounded : read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat - count
  appliedSublist : applied.Sublist read
  movedSublist : moved.Sublist read
  perm : (applied ++ moved).Perm read
  applies : applied.foldlM (applyPendingDeposit config checks) state = .ok pass.state
  -- It reads no deposit for which `stop` is true.
  noneStop : ∀ deposit ∈ read, stop deposit = false
  -- If deposits remain, it stopped at one for which `stop` is true, or at the limit per epoch.
  --
  -- Otherwise that deposit takes churn, and it would take more than the churn available.
  --
  -- After the deposits it applied, no validator with its key exits or is withdrawn.
  --
  -- The pass records that it reached the churn.
  stops : ∀ deposit tail, pass.rest = deposit :: tail →
    stop deposit = true ∨ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ count + read.length ∨
      (depositTargetStatus pass.state nextEpoch deposit.pubkey deposit.withdrawalCredentials = .ok
          (false, false) ∧
        available.toNat < pass.processed.toNat + deposit.amount.toNat ∧ pass.churnReached = true)
  -- In every other case it records that it did not reach the churn.
  reached : pass.churnReached = true →
    ∃ deposit tail, pass.rest = deposit :: tail ∧ stop deposit = false ∧
      count + read.length < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
  -- `statuses` holds the two tests of each deposit read, on the state the pass reads it in.
  statusesLength : statuses.length = read.length
  -- That state is the state after the deposits applied before it.
  statusesAt : ∀ (i : Nat) (h : i < read.length) (hs : i < statuses.length), ∃ mid,
    (selectByStatus (· != (true, false)) (read.take i) (statuses.take i)).foldlM
        (applyPendingDeposit config checks) state = .ok mid ∧
      depositTargetStatus mid nextEpoch read[i].pubkey read[i].withdrawalCredentials = .ok
          statuses[i]
  -- The tests are those at the start of the pass, unless from Izar no validator had the key then.
  statusStart : ∀ p ∈ read.zip statuses,
    depositTargetStatus state nextEpoch p.1.pubkey p.1.withdrawalCredentials = .ok p.2 ∨
      (.izar ≤ fork ∧ depositTargetPosition state p.1.pubkey p.1.withdrawalCredentials = none)
  -- The churn that it uses grows by the amount of each deposit it reads that takes churn.
  --
  -- Those are the deposits whose validator neither exits nor is withdrawn.
  --
  -- The churn grows by nothing else.
  used : pass.processed.toNat =
    processed.toNat + pendingAmount (selectByStatus (· == (false, false)) read statuses)
  -- `applied` holds the deposits of `read` that are not in `moved`.
  appliedFilter : applied = selectByStatus (· != (true, false)) read statuses
  -- `moved` holds exactly the deposits of `read` whose validator exits and is not withdrawn.
  movedFilter : moved = selectByStatus (· == (true, false)) read statuses
  -- The tests of each deposit read succeed at the start of the pass.
  statusOk : ∀ deposit ∈ read, ∃ status,
    depositTargetStatus state nextEpoch deposit.pubkey deposit.withdrawalCredentials = .ok status

/-- The tests that a pass reads before a deposit it applies, followed by those of the rest.

The rest of the pass starts on the state after that deposit. -/
private theorem statuses_applied {deposit : PendingDeposit} {next : BeaconState preset fork}
    {nextEpoch : Epoch} {status : Bool × Bool} {read : List PendingDeposit}
    {statuses : List (Bool × Bool)}
    (found : depositTargetStatus state nextEpoch deposit.pubkey deposit.withdrawalCredentials = .ok
        status)
    (step : applyPendingDeposit config checks state deposit = .ok next)
    (keep : (status != (true, false)) = true)
    (statusesAt : ∀ (i : Nat) (h : i < read.length) (hs : i < statuses.length), ∃ mid,
      (selectByStatus (· != (true, false)) (read.take i) (statuses.take i)).foldlM
          (applyPendingDeposit config checks) next = .ok mid ∧
        depositTargetStatus mid nextEpoch read[i].pubkey read[i].withdrawalCredentials = .ok
            statuses[i])
    (statusStart : ∀ p ∈ read.zip statuses,
      depositTargetStatus next nextEpoch p.1.pubkey p.1.withdrawalCredentials = .ok p.2 ∨
        (.izar ≤ fork ∧ depositTargetPosition next p.1.pubkey p.1.withdrawalCredentials = none))
    (statusOk : ∀ d ∈ read, ∃ s, depositTargetStatus next nextEpoch d.pubkey d.withdrawalCredentials
        = .ok s) :
    (∀ (i : Nat) (h : i < (deposit :: read).length) (hs : i < (status :: statuses).length),
      ∃ mid, (selectByStatus (· != (true, false)) ((deposit :: read).take i)
          ((status :: statuses).take i)).foldlM (applyPendingDeposit config checks) state =
            .ok mid ∧
        depositTargetStatus mid nextEpoch (deposit :: read)[i].pubkey (deposit ::
            read)[i].withdrawalCredentials =
          .ok (status :: statuses)[i]) ∧
    (∀ p ∈ (deposit :: read).zip (status :: statuses),
      depositTargetStatus state nextEpoch p.1.pubkey p.1.withdrawalCredentials = .ok p.2 ∨
        (.izar ≤ fork ∧ depositTargetPosition state p.1.pubkey p.1.withdrawalCredentials = none)) ∧
    (∀ d ∈ deposit :: read, ∃ s, depositTargetStatus state nextEpoch d.pubkey
        d.withdrawalCredentials = .ok s) := by
  refine ⟨fun i h hs => ?_, fun p member => ?_, fun d member => ?_⟩
  · cases i with
    | zero => exact ⟨state, rfl, found⟩
    | succ j =>
      obtain ⟨mid, folded, read⟩ := statusesAt j (by simpa using h) (by simpa using hs)
      refine ⟨mid, ?_, by simpa using read⟩
      simp only [List.take_succ_cons, selectByStatus_cons, keep, ↓reduceIte, List.foldlM_cons,
        bind, Except.bind, step]
      exact folded
  · simp only [List.zip_cons_cons, List.mem_cons] at member
    rcases member with rfl | member
    · exact .inl found
    rcases statusStart p member with same | ⟨pq, unknown⟩
    · -- The deposit keeps the tests of every key, except a key that no validator had.
      rcases depositTargetStatus_applyPendingDeposit step nextEpoch p.1.pubkey
          p.1.withdrawalCredentials with
        kept | ⟨pq, unknown, -⟩
      · exact .inl (kept.symm.trans same)
      · exact .inr ⟨pq, unknown⟩
    · exact .inr ⟨pq, depositTargetPosition_applyPendingDeposit step unknown⟩
  · rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, found⟩
    obtain ⟨s, okS⟩ := statusOk d member
    rcases depositTargetStatus_applyPendingDeposit step nextEpoch d.pubkey d.withdrawalCredentials
      with
      kept | ⟨-, unknown, -⟩
    · exact ⟨s, kept.symm.trans okS⟩
    · exact ⟨_, depositTargetStatus_of_not_mem unknown⟩

/-- The tests that a pass reads before a deposit it postpones, followed by those of the rest.

The rest of the pass starts on the same state. -/
private theorem statuses_postponed {deposit : PendingDeposit} {nextEpoch : Epoch}
    {status : Bool × Bool} {read : List PendingDeposit} {statuses : List (Bool × Bool)}
    (found : depositTargetStatus state nextEpoch deposit.pubkey deposit.withdrawalCredentials = .ok
        status)
    (skip : (status != (true, false)) = false)
    (statusesAt : ∀ (i : Nat) (h : i < read.length) (hs : i < statuses.length), ∃ mid,
      (selectByStatus (· != (true, false)) (read.take i) (statuses.take i)).foldlM
          (applyPendingDeposit config checks) state = .ok mid ∧
        depositTargetStatus mid nextEpoch read[i].pubkey read[i].withdrawalCredentials = .ok
            statuses[i])
    (statusStart : ∀ p ∈ read.zip statuses,
      depositTargetStatus state nextEpoch p.1.pubkey p.1.withdrawalCredentials = .ok p.2 ∨
        (.izar ≤ fork ∧ depositTargetPosition state p.1.pubkey p.1.withdrawalCredentials = none)) :
    (∀ (i : Nat) (h : i < (deposit :: read).length) (hs : i < (status :: statuses).length),
      ∃ mid, (selectByStatus (· != (true, false)) ((deposit :: read).take i)
          ((status :: statuses).take i)).foldlM (applyPendingDeposit config checks) state =
            .ok mid ∧
        depositTargetStatus mid nextEpoch (deposit :: read)[i].pubkey (deposit ::
            read)[i].withdrawalCredentials =
          .ok (status :: statuses)[i]) ∧
    (∀ p ∈ (deposit :: read).zip (status :: statuses),
      depositTargetStatus state nextEpoch p.1.pubkey p.1.withdrawalCredentials = .ok p.2 ∨
        (.izar ≤ fork ∧ depositTargetPosition state p.1.pubkey p.1.withdrawalCredentials = none)) :=
            by
  refine ⟨fun i h hs => ?_, fun p member => ?_⟩
  · cases i with
    | zero => exact ⟨state, rfl, found⟩
    | succ j =>
      obtain ⟨mid, folded, read⟩ := statusesAt j (by simpa using h) (by simpa using hs)
      refine ⟨mid, ?_, by simpa using read⟩
      simp only [List.take_succ_cons, selectByStatus_cons, skip, Bool.false_eq_true,
        ↓reduceIte]
      exact folded
  · simp only [List.zip_cons_cons, List.mem_cons] at member
    rcases member with rfl | member
    · exact .inl found
    · exact statusStart p member

/-- A pass that reads nothing meets the facts on statuses. -/
private theorem facts_nil {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    {processed : Gwei} {count : Nat} {postponed : Array PendingDeposit}
    {deposits : List PendingDeposit} {pass : PendingDepositsPass preset fork}
    (split : deposits = pass.rest) (pushed : pass.postponed.toList = postponed.toList)
    (same : pass.state = state) (processedSame : pass.processed = processed)
    (stops : ∀ deposit tail, pass.rest = deposit :: tail →
      stop deposit = true ∨ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ count + 0 ∨
        (depositTargetStatus pass.state nextEpoch deposit.pubkey deposit.withdrawalCredentials = .ok
            (false, false) ∧
          available.toNat < pass.processed.toNat + deposit.amount.toNat ∧
            pass.churnReached = true))
    (reached : pass.churnReached = true →
      ∃ deposit tail, pass.rest = deposit :: tail ∧ stop deposit = false ∧
        count + 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) :
    PassPendingDepositsFacts config checks stop nextEpoch available state processed count
      postponed deposits pass [] [] [] [] where
  split := by simpa using split
  pushed := by simpa using pushed
  bounded := by simp
  appliedSublist := List.nil_sublist _
  movedSublist := List.nil_sublist _
  perm := List.Perm.refl _
  applies := by rw [same]; rfl
  noneStop := by simp
  stops := by simpa using stops
  reached := by simpa using reached
  statusesLength := rfl
  statusesAt := fun _ h => absurd h (Nat.not_lt_zero _)
  statusStart := by simp
  used := by simp [processedSame, pendingAmount]
  appliedFilter := rfl
  movedFilter := rfl
  statusOk := by simp

/-- A pass reads a prefix of its deposits, applies some of them and postpones the others.

It reads the tests of a deposit at the point it reads the deposit. -/
theorem passPendingDeposits_applied {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} :
    -- The deposits, the state, the churn used, the count, the postponed deposits and the result.
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      -- The pass over `deposits` gives `pass`.
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      -- Some lists `read`, `applied` and `moved` witness the pass.
      ∃ (read applied moved : List PendingDeposit) (statuses : List (Bool × Bool)),
        -- The pass reads `read`, applies `applied`, postpones `moved` and counts its churn.
        PassPendingDepositsFacts config checks stop nextEpoch available state processed count
          -- It postpones exactly the deposits of `read` whose validator exits and is not withdrawn.
          postponed deposits pass.1 read applied moved statuses
  | [], _, _, _, _, _, computed => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], [], [], [], facts_nil rfl rfl rfl rfl (by simp) (by simp)⟩
  | deposit :: rest, state, processed, count, postponed, pass, computed => by
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · rename_i stopped
      cases computed
      refine ⟨[], [], [], [], facts_nil rfl rfl rfl rfl ?_ (by simp)⟩
      rintro _ _ ⟨⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at stopped
      exact stopped.imp_right Or.inl
    rename_i continues
    -- The pass reads this deposit, so `stop` is false there and the count is below the limit.
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true,
      Nat.not_le] at continues
    obtain ⟨reads, below⟩ := continues
    split at computed
    · cases computed
    rename_i status found
    -- The pass reads the two tests of the validator with the key of the deposit.
    have foundOk := liftAccessor_ok.mp found
    split at computed
    · rename_i isWithdrawn
      split at computed
      · cases computed
      rename_i step
      split at computed
      · cases computed
      cases computed
      obtain ⟨read, applied, moved, statuses, facts⟩ :=
        passPendingDeposits_applied (deposits := rest) ‹_›
      have within := facts.bounded
      -- A deposit credited outside the churn neither waits nor takes churn.
      have keep : (status != (true, false)) = true := by
        revert isWithdrawn; cases status with | mk e w => cases e <;> cases w <;> simp_all
      have outside : (status == (false, false)) = false := by
        revert isWithdrawn; cases status with | mk e w => cases e <;> cases w <;> simp_all
      obtain ⟨statusesAt, statusStart, statusOk⟩ := statuses_applied foundOk step keep
        facts.statusesAt facts.statusStart facts.statusOk
      refine ⟨deposit :: read, deposit :: applied, moved, status :: statuses,
        { split := congrArg (deposit :: ·) facts.split
          pushed := facts.pushed
          bounded := by simp only [List.length_cons]; omega
          appliedSublist := facts.appliedSublist.cons_cons _
          movedSublist := facts.movedSublist.cons _
          perm := facts.perm.cons deposit
          applies := ?_
          noneStop := List.forall_mem_cons.mpr ⟨reads, facts.noneStop⟩
          stops := fun _ _ head => (facts.stops _ _ head).imp_right
            (Or.imp_left (by simp only [List.length_cons]; omega))
          reached := fun flagged => (facts.reached flagged).imp fun _ =>
            .imp fun _ ⟨front, unstopped, under⟩ =>
              ⟨front, unstopped, by simp only [List.length_cons]; omega⟩
          statusesLength := by simp [facts.statusesLength]
          statusesAt := statusesAt
          statusStart := statusStart
          used := by simp only [selectByStatus_cons, outside, Bool.false_eq_true, ↓reduceIte,
            facts.used]
          appliedFilter := by simp only [selectByStatus_cons, keep, ↓reduceIte,
            facts.appliedFilter]
          movedFilter := by
            have notMoved : (status == (true, false)) = false := by
              revert keep; cases status with | mk e w => cases e <;> cases w <;> simp_all
            simp only [selectByStatus_cons, notMoved, Bool.false_eq_true, ↓reduceIte,
              facts.movedFilter]
          statusOk := statusOk }⟩
      simp only [List.foldlM_cons, bind, Except.bind, step]
      exact facts.applies
    rename_i notWithdrawn
    split at computed
    · rename_i isExited
      split at computed
      · cases computed
      cases computed
      obtain ⟨read, applied, moved, statuses, facts⟩ :=
        passPendingDeposits_applied (deposits := rest) ‹_›
      have within := facts.bounded
      -- Its validator exits and is not withdrawn, so the deposit waits.
      have skip : (status != (true, false)) = false := by
        revert isExited notWithdrawn; cases status with | mk e w => cases e <;> cases w <;> simp_all
      have isMoved : (status == (true, false)) = true := by
        revert skip; cases status with | mk e w => cases e <;> cases w <;> simp_all
      have outside : (status == (false, false)) = false := by
        revert isExited; cases status with | mk e w => cases e <;> cases w <;> simp_all
      obtain ⟨statusesAt, statusStart⟩ :=
        statuses_postponed foundOk skip facts.statusesAt facts.statusStart
      refine ⟨deposit :: read, applied, deposit :: moved, status :: statuses,
        { split := congrArg (deposit :: ·) facts.split
          pushed := ?_
          bounded := by simp only [List.length_cons]; omega
          appliedSublist := facts.appliedSublist.cons _
          movedSublist := facts.movedSublist.cons_cons _
          perm := List.perm_middle.trans (facts.perm.cons deposit)
          applies := facts.applies
          noneStop := List.forall_mem_cons.mpr ⟨reads, facts.noneStop⟩
          stops := fun _ _ head => (facts.stops _ _ head).imp_right
            (Or.imp_left (by simp only [List.length_cons]; omega))
          reached := fun flagged => (facts.reached flagged).imp fun _ =>
            .imp fun _ ⟨front, unstopped, under⟩ =>
              ⟨front, unstopped, by simp only [List.length_cons]; omega⟩
          statusesLength := by simp [facts.statusesLength]
          statusesAt := statusesAt
          statusStart := statusStart
          used := by simp only [selectByStatus_cons, outside, Bool.false_eq_true, ↓reduceIte,
            facts.used]
          appliedFilter := by simp only [selectByStatus_cons, skip, Bool.false_eq_true,
            ↓reduceIte, facts.appliedFilter]
          movedFilter := by simp only [selectByStatus_cons, isMoved, ↓reduceIte,
            facts.movedFilter]
          statusOk := List.forall_mem_cons.mpr ⟨⟨status, foundOk⟩, facts.statusOk⟩ }⟩
      -- The deposit waits after those that earlier steps postponed.
      rw [facts.pushed, Array.toList_push, List.append_assoc]
      rfl
    rename_i notExited
    simp only [Bool.not_eq_true] at notWithdrawn notExited
    split at computed
    · cases computed
    rename_i total checked
    have sum := (addChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp checked))).2
    -- The deposit takes churn, since neither test of its validator held.
    have inside : (status == (false, false)) = true := by
      revert notExited notWithdrawn; cases status with | mk e w => cases e <;> cases w <;> simp_all
    split at computed
    · rename_i over
      cases computed
      -- The deposit does not fit in the churn available.
      have beyond : available.toNat < processed.toNat + deposit.amount.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp over
        omega
      refine ⟨[], [], [], [], facts_nil rfl rfl rfl rfl ?_
        (fun _ => ⟨deposit, rest, rfl, reads, by simpa using below⟩)⟩
      rintro _ _ ⟨⟩
      exact Or.inr (Or.inr ⟨foundOk.trans (congrArg _ (Prod.ext notExited notWithdrawn)),
        beyond, rfl⟩)
    split at computed
    · cases computed
    rename_i step
    split at computed
    · cases computed
    cases computed
    obtain ⟨read, applied, moved, statuses, facts⟩ :=
      passPendingDeposits_applied (deposits := rest) ‹_›
    have within := facts.bounded
    -- The deposit takes churn, so it does not wait.
    have keep : (status != (true, false)) = true := by
      revert notExited; cases status with | mk e w => cases e <;> cases w <;> simp_all
    have notMoved : (status == (true, false)) = false := by
      revert notExited; cases status with | mk e w => cases e <;> cases w <;> simp_all
    obtain ⟨statusesAt, statusStart, statusOk⟩ := statuses_applied foundOk step keep
      facts.statusesAt facts.statusStart facts.statusOk
    refine ⟨deposit :: read, deposit :: applied, moved, status :: statuses,
      { split := congrArg (deposit :: ·) facts.split
        pushed := facts.pushed
        bounded := by simp only [List.length_cons]; omega
        appliedSublist := facts.appliedSublist.cons_cons _
        movedSublist := facts.movedSublist.cons _
        perm := facts.perm.cons deposit
        applies := ?_
        noneStop := List.forall_mem_cons.mpr ⟨reads, facts.noneStop⟩
        stops := fun _ _ head => (facts.stops _ _ head).imp_right
          (Or.imp_left (by simp only [List.length_cons]; omega))
        reached := fun flagged => (facts.reached flagged).imp fun _ =>
          .imp fun _ ⟨front, unstopped, under⟩ =>
            ⟨front, unstopped, by simp only [List.length_cons]; omega⟩
        statusesLength := by simp [facts.statusesLength]
        statusesAt := statusesAt
        statusStart := statusStart
        used := ?_
        appliedFilter := by simp only [selectByStatus_cons, keep, ↓reduceIte,
          facts.appliedFilter]
        movedFilter := by simp only [selectByStatus_cons, notMoved, Bool.false_eq_true,
          ↓reduceIte, facts.movedFilter]
        statusOk := statusOk }⟩
    · simp only [List.foldlM_cons, bind, Except.bind, step]
      exact facts.applies
    · have used := facts.used
      simp only [selectByStatus_cons, inside, ↓reduceIte, pendingAmount, List.map_cons,
        List.sum_cons] at used ⊢
      omega

/-- A reflexive, transitive relation holds across a pass over the pending deposits.

It must hold across each deposit that the pass applies, which is one of the deposits of the pass.

The deposits that the pass does not reach are deposits of the pass.

Each deposit it postpones was already postponed, or is a deposit of the pass. -/
theorem passPendingDeposits_of_mem
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      (∀ {s t} {d : PendingDeposit}, d ∈ deposits → applyOne s d = .ok t → R s t) →
      passPendingDeposits config checks stop nextEpoch available state processed count
        postponed deposits applyOne = .ok pass →
      R state pass.1.state ∧ (∀ d ∈ pass.1.rest, d ∈ deposits) ∧
        ∀ d ∈ pass.1.postponed, d ∈ postponed ∨ d ∈ deposits
  | [], _, _, _, _, _, _, computed => by
    cases computed
    exact ⟨refl _, by simp, fun _ member => .inl member⟩
  | d :: rest, state, processed, count, postponed, pass, admit, computed => by
    -- The deposits after the first are deposits of the pass too.
    have later : ∀ {s t} {e : PendingDeposit}, e ∈ rest → applyOne s e = .ok t → R s t :=
      fun member ok => admit (List.mem_cons_of_mem _ member) ok
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    repeat' (split at computed <;> try cases computed)
    -- The pass stops at this deposit: it applies nothing and postpones nothing more.
    all_goals first
      | exact ⟨refl _, fun _ member => member, fun _ member => .inl member⟩
      | obtain ⟨kept, left, moved⟩ := passPendingDeposits_of_mem R refl trans later ‹_›
        first
          -- The pass applies this deposit, then goes on with the rest.
          | exact ⟨trans (admit (List.mem_cons.mpr (.inl rfl)) ‹_›) kept,
              fun e member => List.mem_cons_of_mem _ (left e member),
              fun e member => (moved e member).imp_right (List.mem_cons_of_mem _)⟩
          -- The pass postpones this deposit, then goes on with the rest.
          | exact ⟨kept, fun e member => List.mem_cons_of_mem _ (left e member),
              fun e member => (moved e member).elim
                (fun pushed => (Array.mem_push.mp pushed).elim .inl
                  fun same => .inr (List.mem_cons.mpr (.inl same)))
                fun inside => .inr (List.mem_cons_of_mem _ inside)⟩

/-- A reflexive, transitive relation holds across a pass over the pending deposits. -/
theorem passPendingDeposits_of
    -- A relation `R` between states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- It is reflexive.
    (refl : ∀ s, R s s)
    -- It is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- The pass applies each deposit with `applyOne`.
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    -- The relation holds across the application of each deposit.
    (admit : ∀ {s t} {d : PendingDeposit},
      applyOne s d = .ok t → R s t)
    -- The stop test `stop`, the next epoch `nextEpoch` and the churn `available` of a pass.
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    -- The deposits `deposits`, the state `state` and the churn used `processed`.
    {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
    -- The count `count`, the postponed deposits `postponed`, and the result `pass`.
    {count : Nat} {postponed : Array PendingDeposit} {pass}
    -- The pass over `deposits` gives `pass`.
    (computed : passPendingDeposits config checks stop nextEpoch available state processed count
      postponed deposits applyOne = .ok pass) :
    -- The relation holds from `state` to the state of the pass.
    R state pass.1.state :=
  (passPendingDeposits_of_mem R refl trans (fun _ ok => admit ok) computed).1

/-- The pending-deposit step is a pass in a relation, then a write of a queue and a carry.

The relation must hold across each deposit applied, which is one of the queue at the start.

Each deposit of the new queue is one of the queue at the start. -/
theorem processPendingDeposits_of_mem
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    {electra : .pectra ≤ fork}
    (admit : ∀ {s t} {d : PendingDeposit}, d ∈ (state.pendingDeposits electra).data →
      applyOne s d = .ok t → R s t)
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    ∃ (mid : BeaconState preset fork) (pending : PendingDeposits preset fork) (carried : Gwei),
      R state mid ∧ (∀ d ∈ pending.data, d ∈ (state.pendingDeposits electra).data) ∧
      after = { mid with pendingDeposits := fun _ => pending,
                         depositBalanceToConsume := fun _ => carried } := by
  obtain ⟨_, _, _, _, pass, pending, carried, _, _, _, _, passed, rfl, queue, _⟩ :=
    processPendingDeposits_pass_writes computed
  obtain ⟨kept, left, moved⟩ := passPendingDeposits_of_mem R refl trans
    (fun member ok => admit (Array.mem_toList_iff.mp member) ok) passed
  refine ⟨_, pending, carried, kept, fun d member => ?_, rfl⟩
  -- The new queue is the part not reached, then the postponed deposits, all from the queue.
  rw [queue, Array.mem_append] at member
  rcases member with notReached | postponed
  · exact Array.mem_toList_iff.mp (left d (by simpa using notReached))
  · rcases moved d postponed with none | inside
    · simp at none
    · exact Array.mem_toList_iff.mp inside

/-- The pending-deposit step preserves a relation through the pass and its final write. -/
theorem processPendingDeposits_of
    -- A relation `R` between states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- It is reflexive.
    (refl : ∀ s, R s s)
    -- It is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- The pass applies each deposit with `applyOne`.
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    -- The relation holds across the application of each deposit.
    (admit : ∀ {s t} {d : PendingDeposit},
      applyOne s d = .ok t → R s t)
    -- It holds across a write of the queue and of the balance left to consume.
    (finish : ∀ s pending carried,
      R s { s with pendingDeposits := pending, depositBalanceToConsume := carried })
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  obtain ⟨_, _, _, kept, -, rfl⟩ :=
    processPendingDeposits_of_mem R refl trans (fun _ ok => admit ok) computed
  exact trans kept (finish _ _ _)

/-! ## Izar's pending deposits -/

/-- The validator that a pending deposit creates from Izar joins the registry with these fields. -/
def addPendingValidator (state : BeaconState preset fork) (deposit : PendingDeposit) :
    Except TransitionError (BeaconState preset fork) :=
  addValidatorToRegistry state (requestPubkey (requestXmssPubkey deposit.pubkey.bytes))
    deposit.withdrawalCredentials deposit.amount (requestXmssPubkey deposit.pubkey.bytes)
    (deposit.signature.extract 0 40)

/-- From Izar the ready deposits each add a validator in order, and the queue keeps the rest. -/
theorem processPendingDepositsIzar_ok {electra : .pectra ≤ fork}
    -- The pending-deposits step of Izar takes `state` to `after`.
    (computed : processPendingDepositsIzar state electra = .ok after) :
    -- The finalized epoch of `state` starts at the slot `finalizedSlot`.
    ∃ (finalizedSlot : Slot) (applied : BeaconState preset fork)
      (pending : PendingDeposits preset fork),
      computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot ∧
      -- Adding a validator for each ready deposit, in order, gives `applied`.
      (readyPendingDeposits state electra finalizedSlot).foldlM addPendingValidator state =
        .ok applied ∧
      -- The queue `pending` holds the deposits past the ready ones.
      pending.data = (state.pendingDeposits electra).data.extract
        (readyPendingDeposits state electra finalizedSlot).length ∧
      -- The state `after` is `applied` with the queue `pending`.
      after = { applied with pendingDeposits := fun _ => pending } := by
  simp only [processPendingDepositsIzar, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨finalizedSlot, start, applied, fold, rfl⟩ := computed
  exact ⟨finalizedSlot, applied, _, start, fold, rfl, rfl⟩

/-- The ready deposits are a prefix of the queue. -/
theorem readyPendingDeposits_prefix {electra : .pectra ≤ fork} {finalizedSlot : Slot} :
    readyPendingDeposits state electra finalizedSlot <+:
      (state.pendingDeposits electra).data.toList :=
  (List.take_prefix _ _).trans (List.takeWhile_prefix _)

/-- The queue is the ready deposits, then the queue that stays. -/
theorem readyPendingDeposits_append {electra : .pectra ≤ fork} {finalizedSlot : Slot} :
    readyPendingDeposits state electra finalizedSlot ++
        ((state.pendingDeposits electra).data.extract
          (readyPendingDeposits state electra finalizedSlot).length).toList =
      (state.pendingDeposits electra).data.toList := by
  obtain ⟨rest, split⟩ := readyPendingDeposits_prefix (state := state) (electra := electra)
    (finalizedSlot := finalizedSlot)
  have size : (state.pendingDeposits electra).data.size =
      (readyPendingDeposits state electra finalizedSlot).length + rest.length := by
    rw [← Array.length_toList, ← split, List.length_append]
  rw [Array.toList_extract, List.extract_eq_take_drop, size, ← split]
  simp

/-- An epoch reads at most `MAX_PENDING_DEPOSITS_PER_EPOCH_IZAR` ready deposits. -/
theorem readyPendingDeposits_length_le {electra : .pectra ≤ fork} {finalizedSlot : Slot} :
    (readyPendingDeposits state electra finalizedSlot).length ≤
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH_IZAR.toNat :=
  List.length_take_le _ _

/-- The most pending deposits that one epoch processes, at any fork.

The limit is 16 on mainnet before Izar and 128 from Izar. -/
def maxPendingDepositsPerEpoch (preset : Preset) : Nat :=
  max preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat preset.MAX_PENDING_DEPOSITS_PER_EPOCH_IZAR.toNat

/-- Each ready deposit entered the queue at or before the first slot of the finalized epoch. -/
theorem slot_le_of_mem_readyPendingDeposits {electra : .pectra ≤ fork} {finalizedSlot : Slot}
    {deposit : PendingDeposit}
    (member : deposit ∈ readyPendingDeposits state electra finalizedSlot) :
    deposit.slot ≤ finalizedSlot := by
  have kept := List.all_takeWhile (p := (·.slot ≤ finalizedSlot))
    (l := (state.pendingDeposits electra).data.toList)
  simpa using List.all_eq_true.mp kept deposit (List.mem_of_mem_take member)

/-- Izar's step on the pending deposits keeps a relation that holds across a new validator.

The relation must also hold across the write of the queue. -/
theorem processPendingDepositsIzar_of (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s) (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- The relation holds across the addition of a validator for a deposit.
    (add : ∀ {s t : BeaconState preset fork} {d : PendingDeposit},
      addPendingValidator s d = .ok t → R s t)
    -- It holds across a write of the queue and of the carried balance.
    (finish : ∀ s pending carried,
      R s { s with pendingDeposits := pending, depositBalanceToConsume := carried })
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposits step of Izar takes `state` to `after`, and the relation holds across it.
    (computed : processPendingDepositsIzar state electra = .ok after) : R state after := by
  obtain ⟨_, applied, pending, -, fold, -, rfl⟩ := processPendingDepositsIzar_ok computed
  exact trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => add ok) fold)
    (finish applied (fun _ => pending) applied.depositBalanceToConsume)

/-- The validator that a pending deposit creates from Izar. -/
def pendingValidator (preset : Preset) (fork : Base.Fork) (deposit : PendingDeposit) : Validator :=
  validatorOfDeposit preset fork (requestPubkey (requestXmssPubkey deposit.pubkey.bytes))
    deposit.withdrawalCredentials deposit.amount (requestXmssPubkey deposit.pubkey.bytes)
    (deposit.signature.extract 0 40)

/-- From Izar the registry gains one validator for each ready deposit, in order. -/
theorem processPendingDepositsIzar_registry {electra : .pectra ≤ fork}
    -- The pending-deposits step of Izar takes `state` to `after`.
    (computed : processPendingDepositsIzar state electra = .ok after) :
    -- The finalized epoch of `state` starts at the slot `finalizedSlot`.
    ∃ finalizedSlot, computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch =
        .ok finalizedSlot ∧
      -- The registry gains one validator for each ready deposit, in order.
      after.validators.data = state.validators.data ++
        ((readyPendingDeposits state electra finalizedSlot).map
          (pendingValidator preset fork)).toArray ∧
      -- The queue keeps the deposits past the ready ones.
      (after.pendingDeposits electra).data = (state.pendingDeposits electra).data.extract
        (readyPendingDeposits state electra finalizedSlot).length := by
  obtain ⟨finalizedSlot, applied, pending, start, fold, rest, rfl⟩ :=
    processPendingDepositsIzar_ok computed
  refine ⟨finalizedSlot, start, ?_, rest⟩
  dsimp only
  clear rest start computed
  generalize readyPendingDeposits state electra finalizedSlot = ready at fold
  induction ready generalizing state with
  | nil => cases fold; simp
  | cons d ready ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨next, added, fold⟩ := bind_ok_iff.mp fold
    rw [ih fold, addValidatorToRegistry_validators_eq_push added]
    exact Array.toList_inj.mp (by simp [pendingValidator])

/-- A list with one entry for each of `n` validators grows to one for each of `m`.

The first `n` entries stay, and each later entry is an old one or zero. -/
structure Appended {α : Type} [Zero α] (n m : Nat) (before after : Array α) : Prop where
  below : ∀ i < n, after[i]? = before[i]?
  above : ∀ i x, after[i]? = some x → before[i]? = some x ∨ (x = 0 ∧ n ≤ i)
  size : before.size = n → after.size = m
  fresh : ∀ i, n ≤ i → i < m → after[i]? = some 0

theorem Appended.refl {α : Type} [Zero α] (n : Nat) (a : Array α) : Appended n n a a :=
  ⟨fun _ _ => rfl, fun _ _ found => .inl found, id,
    fun _ low high => absurd high (Nat.not_lt_of_le low)⟩

theorem Appended.trans {α : Type} [Zero α] {n m k : Nat} {a b c : Array α} (le : n ≤ m)
    (one : Appended n m a b) (two : Appended m k b c) : Appended n k a c := by
  refine ⟨fun i lt => (two.below i (by omega)).trans (one.below i lt), fun i x found => ?_,
    two.size ∘ one.size, fun i low high => ?_⟩
  rcases two.above i x found with old | ⟨zero, above⟩
  · exact one.above i x old
  · exact .inr ⟨zero, by omega⟩
  by_cases inside : i < m
  · exact (two.below i inside).trans (one.fresh i low inside)
  · exact two.fresh i (Nat.le_of_not_lt inside) high

/-- An entry for one new validator, at the end of the registry. -/
theorem Appended.of_entry {α : Type} [Zero α] {n : Nat} {a b : Array α}
    (entry : ∀ i : Nat, b[i]? = if i = n then some 0 else a[i]?) : Appended n (n + 1) a b := by
  refine ⟨fun i lt => by rw [entry, ite_eq_right (by omega)], fun i x found => ?_, fun size => ?_,
    fun i low high => by rw [entry, ite_eq_left (by omega)]⟩
  · rw [entry] at found
    split at found
    · exact .inr ⟨(Option.some.inj found).symm, by omega⟩
    · exact .inl found
  · have last := entry n
    have next := entry (n + 1)
    rw [ite_eq_left rfl] at last
    rw [ite_eq_right (by omega), show a[n + 1]? = none from
      Array.getElem?_eq_none (by omega)] at next
    have := (Array.getElem?_eq_some_iff.mp last).1
    have := Array.getElem?_eq_none_iff.mp next
    omega

/-- What Izar's step on the pending deposits keeps of the state.

It writes only the queue and the lists with one entry for each validator.

Every old validator keeps its record, its balance, its flags and its score. -/
structure IzarPendingFrame (state after : BeaconState preset fork) (electra : .pectra ≤ fork) :
    Prop where
  rest : after = { state with
    validators := after.validators
    balances := after.balances
    previousEpochParticipation := after.previousEpochParticipation
    currentEpochParticipation := after.currentEpochParticipation
    inactivityScores := after.inactivityScores
    pendingDeposits := after.pendingDeposits }
  /-- The registry gains one validator for each deposit that left the front of the queue. -/
  registry : ∃ ready : List PendingDeposit,
    ready ++ (after.pendingDeposits electra).data.toList =
      (state.pendingDeposits electra).data.toList ∧
    after.validators.data = state.validators.data ++
      (ready.map (pendingValidator preset fork)).toArray
  previous : ∀ altair, Appended state.validators.data.size after.validators.data.size
    (state.previousEpochParticipation altair).data (after.previousEpochParticipation altair).data
  current : ∀ altair, Appended state.validators.data.size after.validators.data.size
    (state.currentEpochParticipation altair).data (after.currentEpochParticipation altair).data
  scores : ∀ altair, Appended state.validators.data.size after.validators.data.size
    (state.inactivityScores altair).data (after.inactivityScores altair).data
  /-- Every old validator keeps its balance. -/
  balances : ∀ i < state.validators.data.size, after.balances.data[i]? = state.balances.data[i]?

theorem IzarPendingFrame.size_le {electra : .pectra ≤ fork}
    (frame : IzarPendingFrame state after electra) :
    state.validators.data.size ≤ after.validators.data.size := by
  obtain ⟨_, -, eq⟩ := frame.registry
  rw [eq, Array.size_append]
  exact Nat.le_add_right _ _

/-- Izar's step on the pending deposits keeps every validator at its position. -/
theorem IzarPendingFrame.getElem? {electra : .pectra ≤ fork}
    (frame : IzarPendingFrame state after electra) {i : Nat}
    (inside : i < state.validators.data.size) :
    after.validators.data[i]? = state.validators.data[i]? := by
  obtain ⟨_, -, eq⟩ := frame.registry
  rw [eq, Array.getElem?_append_left inside]

/-- Izar's step on the pending deposits forms this frame. -/
theorem processPendingDepositsIzar_frame {electra : .pectra ≤ fork}
    (computed : processPendingDepositsIzar state electra = .ok after) :
    IzarPendingFrame state after electra := by
  obtain ⟨slot, -, registry, queue⟩ := processPendingDepositsIzar_registry computed
  obtain ⟨_, applied, pending, -, fold, -, rfl⟩ := processPendingDepositsIzar_ok computed
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have kept : applied = { state with
      validators := applied.validators
      balances := applied.balances
      previousEpochParticipation := applied.previousEpochParticipation
      currentEpochParticipation := applied.currentEpochParticipation
      inactivityScores := applied.inactivityScores } ∧
      state.validators.data.size ≤ applied.validators.data.size ∧
      (∀ altair, Appended state.validators.data.size applied.validators.data.size
        (state.previousEpochParticipation altair).data
        (applied.previousEpochParticipation altair).data) ∧
      (∀ altair, Appended state.validators.data.size applied.validators.data.size
        (state.currentEpochParticipation altair).data
        (applied.currentEpochParticipation altair).data) ∧
      (∀ altair, Appended state.validators.data.size applied.validators.data.size
        (state.inactivityScores altair).data (applied.inactivityScores altair).data) ∧
      ∀ i < state.validators.data.size, applied.balances.data[i]? = state.balances.data[i]? := by
    refine foldlM_ok_rel (fun s t : BeaconState preset fork => t = { s with
        validators := t.validators
        balances := t.balances
        previousEpochParticipation := t.previousEpochParticipation
        currentEpochParticipation := t.currentEpochParticipation
        inactivityScores := t.inactivityScores } ∧
        s.validators.data.size ≤ t.validators.data.size ∧
        (∀ altair, Appended s.validators.data.size t.validators.data.size
          (s.previousEpochParticipation altair).data
          (t.previousEpochParticipation altair).data) ∧
        (∀ altair, Appended s.validators.data.size t.validators.data.size
          (s.currentEpochParticipation altair).data
          (t.currentEpochParticipation altair).data) ∧
        (∀ altair, Appended s.validators.data.size t.validators.data.size
          (s.inactivityScores altair).data (t.inactivityScores altair).data) ∧
        ∀ i < s.validators.data.size, t.balances.data[i]? = s.balances.data[i]?)
      (fun _ => ⟨rfl, Nat.le_refl _, fun _ => .refl _ _, fun _ => .refl _ _, fun _ => .refl _ _,
        fun _ _ => rfl⟩) ?_ ?_ fold
    · intro s m t ⟨one, le, p, c, x, b⟩ ⟨two, le', p', c', x', b'⟩
      rw [one] at two
      exact ⟨two, Nat.le_trans le le', fun h => (p h).trans le (p' h),
        fun h => (c h).trans le (c' h), fun h => (x h).trans le (x' h),
        fun i lt => (b' i (Nat.lt_of_lt_of_le lt le)).trans (b i lt)⟩
    · intro s d t ok
      obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok ok
      have size : run.validators.data.size = s.validators.data.size + 1 := by
        rw [run.validatorsOk, Array.size_push]
      refine ⟨rfl, by dsimp only; omega, fun h => ?_, fun h => ?_, fun h => ?_, fun i lt => ?_⟩
      · dsimp only
        rw [size]
        exact .of_entry (run.previousOk h)
      · dsimp only
        rw [size]
        exact .of_entry (run.currentOk h)
      · dsimp only
        rw [size]
        exact .of_entry (run.scoresOk h)
      · exact (run.balancesOk i).trans (ite_eq_right (by rw [run.positionOk altair]; omega))
  obtain ⟨rest, -, previous, current, scores, balances⟩ := kept
  refine ⟨?_, ⟨_, ?_, registry⟩, previous, current, scores, balances⟩
  · dsimp only
    rw [rest]
  · rw [queue]
    exact readyPendingDeposits_append

/-- Izar's step on the pending deposits keeps one balance for each validator. -/
theorem balancesMatch_processPendingDepositsIzar {electra : .pectra ≤ fork}
    (computed : processPendingDepositsIzar state electra = .ok after)
    (holds : BalancesMatch state) : BalancesMatch after :=
  processPendingDepositsIzar_of (fun s t => BalancesMatch s → BalancesMatch t)
    (fun _ holds => holds) (fun one two holds => two (one holds))
    (fun ok => balancesMatch_addValidatorToRegistry ok) (fun _ _ _ holds => holds) computed holds

/-- A pass over the pending deposits keeps one balance for each validator. -/
theorem balancesMatch_passPendingDeposits {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      BalancesMatch state → BalancesMatch pass.1.state :=
  fun computed => passPendingDeposits_of (fun s t => BalancesMatch s → BalancesMatch t)
    (fun _ holds => holds) (fun one two holds => two (one holds))
    (fun ok => (applyPendingDeposit_kept ok).1) computed

/-- The pending deposits of an epoch keep one balance for each validator. -/
theorem balancesMatch_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (holds : BalancesMatch state) : BalancesMatch after :=
  processPendingDeposits_of (fun s t => BalancesMatch s → BalancesMatch t)
    (fun _ holds => holds) (fun one two holds => two (one holds))
    (fun ok => (applyPendingDeposit_kept ok).1) (fun _ _ _ holds => holds) computed holds

/-- A pass with any applicator reads a prefix of its deposits, applies some and postpones the rest.

It reads at most what the limit per epoch still allows.

Unlike `passPendingDeposits_applied`, it says nothing about the tests of the validators. -/
theorem passPendingDeposits_run {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits applyOne = .ok pass →
      ∃ read applied moved : List PendingDeposit,
        deposits = read ++ pass.1.rest ∧ pass.1.postponed.toList = postponed.toList ++ moved ∧
          read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat - count ∧
          applied.Sublist read ∧ moved.Sublist read ∧ (applied ++ moved).Perm read ∧
          applied.foldlM applyOne state = .ok pass.1.state
  | [], _, _, _, _, _, computed => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], [], [], rfl, by simp, by simp, List.nil_sublist _, List.nil_sublist _,
      List.Perm.refl _, rfl⟩
  | deposit :: rest, state, processed, count, postponed, pass, computed => by
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
      exact ⟨[], [], [], rfl, by simp, by simp, List.nil_sublist _, List.nil_sublist _,
        List.Perm.refl _, rfl⟩
    rename_i continues
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at continues
    -- A deposit that the pass applies, then the rest of the pass.
    have applied {next : BeaconState preset fork} {processed' : Gwei} {inner}
        (step : applyOne state deposit = .ok next)
        (more : passPendingDeposits config checks stop nextEpoch available next processed'
          (count + 1) postponed rest applyOne = .ok inner) :
        ∃ read applied moved : List PendingDeposit,
          deposit :: rest = read ++ inner.1.rest ∧
            inner.1.postponed.toList = postponed.toList ++ moved ∧
            read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat - count ∧
            applied.Sublist read ∧ moved.Sublist read ∧ (applied ++ moved).Perm read ∧
            applied.foldlM applyOne state = .ok inner.1.state := by
      obtain ⟨read, applied, moved, split, pushed, bounded, appliedSub, movedSub, perm, applies⟩ :=
        passPendingDeposits_run more
      refine ⟨deposit :: read, deposit :: applied, moved, congrArg (deposit :: ·) split, pushed,
        by simp only [List.length_cons]; omega, appliedSub.cons_cons _, movedSub.cons _,
        perm.cons deposit, ?_⟩
      simp only [List.foldlM_cons, bind, Except.bind, step]
      exact applies
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      split at computed
      · cases computed
      cases computed
      exact applied ‹_› ‹_›
    split at computed
    · split at computed
      · cases computed
      cases computed
      obtain ⟨read, applied, moved, split, pushed, bounded, appliedSub, movedSub, perm, applies⟩ :=
        passPendingDeposits_run ‹_›
      refine ⟨deposit :: read, applied, deposit :: moved, congrArg (deposit :: ·) split, ?_,
        by simp only [List.length_cons]; omega, appliedSub.cons _, movedSub.cons_cons _, ?_,
        applies⟩
      · simpa using pushed
      · exact List.perm_middle.trans (perm.cons deposit)
    split at computed
    · cases computed
    split at computed
    · cases computed
      exact ⟨[], [], [], rfl, by simp, by simp, List.nil_sublist _, List.nil_sublist _,
        List.Perm.refl _, rfl⟩
    split at computed
    · cases computed
    split at computed
    · cases computed
    cases computed
    exact applied ‹_› ‹_›

/-- What the pending deposits of an epoch read, apply and postpone, with the facts on them. -/
structure PendingDepositsRun (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork) := applyPendingDeposit config checks) where
  /-- The prefix of the queue that the epoch reads. -/
  read : List PendingDeposit
  /-- The rest of the queue. -/
  rest : List PendingDeposit
  /-- The deposits of the prefix that are applied. -/
  applied : List PendingDeposit
  /-- The deposits of the prefix that move to the end of the queue. -/
  postponed : List PendingDeposit
  /-- The state after the applied deposits. -/
  next : BeaconState preset fork
  /-- The new queue. -/
  pending : PendingDeposits preset fork
  /-- The new churn left over. -/
  carried : Gwei
  /-- The queue is the prefix, then the rest. -/
  split : (state.pendingDeposits electra).data.toList = read ++ rest
  /-- The new queue is the rest, then the postponed deposits. -/
  pushed : pending.data.toList = rest ++ postponed
  /-- The prefix holds at most the limit per epoch. -/
  bounded : read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
  /-- The applied deposits keep their order in the prefix. -/
  appliedSublist : applied.Sublist read
  /-- The postponed deposits keep their order in the prefix. -/
  postponedSublist : postponed.Sublist read
  /-- The applied and the postponed deposits together are the prefix, up to order. -/
  perm : (applied ++ postponed).Perm read
  /-- The applied deposits, in order, give the state after them. -/
  applies : applied.foldlM applyOne state = .ok next

/-- The state after the applied deposits, with the new queue and the churn left over. -/
abbrev PendingDepositsRun.result {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (run : PendingDepositsRun config checks state electra applyOne) : BeaconState preset fork :=
  { run.next with
    pendingDeposits := fun _ => run.pending
    depositBalanceToConsume := fun _ => run.carried }

/-- The pending deposits of an epoch read a prefix of the queue, at most the limit per epoch.

They apply some of those in order, and move the others to the end of the queue in order.

The state after is the state of those applied, with a new queue and a new churn left over. -/
theorem processPendingDeposits_applied {electra : .pectra ≤ fork}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    ∃ run : PendingDepositsRun config checks state electra applyOne, after = run.result := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, passed, rfl, pending, _⟩ :=
    processPendingDeposits_pass_writes computed
  obtain ⟨read, applied, postponed, split, pushed, bounded, appliedSublist, postponedSublist,
    perm, applies⟩ := passPendingDeposits_run passed
  exact ⟨⟨read, _, applied, postponed, _, _, _, split, by simpa [pending] using pushed,
    by simpa using bounded, appliedSublist, postponedSublist, perm, applies⟩, rfl⟩

/-- A pending deposit retains every existing validator at its index.

A top-up keeps the registry, and a new validator goes after every existing index. -/
theorem applyPendingDeposit_getElem? {fork : Fork} {s t : BeaconState preset fork}
    {deposit : PendingDeposit} (step : applyPendingDeposit config checks s deposit = .ok t)
    {i : Nat} {v : Validator} (previous : s.validators.data[i]? = some v) :
    t.validators.data[i]? = some v := by
  rcases applyPendingDeposit_cases step with rfl | ⟨_, raised⟩ |
    ⟨_, _, added, same | ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact previous
  · rw [increaseBalance_validators raised]
    exact previous
  rotate_left 1
  · -- A validator that exits at once is written at the new end, after every existing index.
    have inside := (Array.getElem?_eq_some_iff.mp previous).1
    rw [(exitAtOnce_spec added position read written).1, Array.getElem?_push]
    simp only [Nat.ne_of_lt inside, ↓reduceIte]
    exact previous
  all_goals
    subst same
    have inside := (Array.getElem?_eq_some_iff.mp previous).1
    have pushed := addValidatorToRegistry_validators_eq_push added
    rw [pushed, Array.getElem?_push]
    simp only [Nat.ne_of_lt inside, ↓reduceIte]
    exact previous

/-- A pending deposit pass retains every existing validator at its index. -/
theorem processPendingDeposits_getElem? {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (ok : processPendingDeposits config checks s electra = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    t.validators.data[i]? = some v :=
  processPendingDeposits_of
    (fun a b => a.validators.data[i]? = some v → b.validators.data[i]? = some v)
    (fun _ => id) (fun one two => two ∘ one)
    (fun step previous => applyPendingDeposit_getElem? step previous) (fun _ _ _ => id) ok
    found

/-- A new validator keeps the pending consolidations. -/
theorem addValidatorToRegistry_pendingConsolidations {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (computed :
      addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot = .ok after) :
    after.pendingConsolidations = state.pendingConsolidations := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- A pending deposit keeps the pending consolidations. -/
theorem applyPendingDeposit_pendingConsolidations {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    after.pendingConsolidations = state.pendingConsolidations := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨_, _, added, same | ⟨_, _, _, -, -, -, -, written⟩⟩
  · rfl
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    rfl
  rotate_left 1
  · -- The exit write sets one validator only.
    obtain ⟨_, rfl⟩ := setValidator_ok written
    have kept := addValidatorToRegistry_pendingConsolidations added
    exact kept
  all_goals
    subst same
    have kept := addValidatorToRegistry_pendingConsolidations added
    exact kept

/-- The pending deposits of an epoch keep the pending consolidations. -/
theorem processPendingDeposits_pendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    after.pendingConsolidations = state.pendingConsolidations :=
  processPendingDeposits_of (fun a b => b.pendingConsolidations = a.pendingConsolidations)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun ok => applyPendingDeposit_pendingConsolidations ok) (fun _ _ _ => rfl) computed

/-- A new validator keeps the slashed balances and the historical roots.

It also keeps the historical summaries. -/
theorem addValidatorToRegistry_history {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (computed :
      addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot = .ok after) :
    after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots ∧
      after.historicalSummaries = state.historicalSummaries := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  exact ⟨rfl, rfl, rfl⟩

/-- A pending deposit keeps the slashed balances and the historical roots.

It also keeps the historical summaries. -/
theorem applyPendingDeposit_history {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots ∧
      after.historicalSummaries = state.historicalSummaries := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨_, _, added, same | ⟨_, _, _, -, -, -, -, written⟩⟩
  · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨rfl, rfl, rfl⟩
  rotate_left 1
  · -- The exit write sets one validator only.
    obtain ⟨_, rfl⟩ := setValidator_ok written
    have kept := addValidatorToRegistry_history added
    exact kept
  all_goals
    subst same
    have kept := addValidatorToRegistry_history added
    exact kept

/-- The pending deposits of an epoch keep the slashed balances and the historical roots.

They also keep the historical summaries. -/
theorem processPendingDeposits_history {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots ∧
      after.historicalSummaries = state.historicalSummaries :=
  processPendingDeposits_of (fun a b => b.slashings = a.slashings ∧
      b.historicalRoots = a.historicalRoots ∧ b.historicalSummaries = a.historicalSummaries)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
    (fun ok => applyPendingDeposit_history ok) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) computed

/-- Before Izar, the tests that a pass reads are those at its start.

So it postpones, applies and charges the deposits by their tests at the start of the pass. -/
theorem PassPendingDepositsFacts.filters_of_lt_pq (before : fork < .izar)
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available processed : Gwei}
    {count : Nat} {postponed : Array PendingDeposit} {deposits : List PendingDeposit}
    {pass : PendingDepositsPass preset fork} {read applied moved : List PendingDeposit}
    {statuses : List (Bool × Bool)}
    (facts : PassPendingDepositsFacts config checks stop nextEpoch available state processed
      count postponed deposits pass read applied moved statuses) :
    pass.processed.toNat = processed.toNat + pendingAmount (read.filter fun deposit =>
        (depositTargetStatus state nextEpoch deposit.pubkey deposit.withdrawalCredentials).toOption
            == some (false, false)) ∧
      applied = read.filter (fun deposit =>
        (depositTargetStatus state nextEpoch deposit.pubkey deposit.withdrawalCredentials).toOption
            != some (true, false)) ∧
      moved = read.filter fun deposit =>
        (depositTargetStatus state nextEpoch deposit.pubkey deposit.withdrawalCredentials).toOption
            == some (true, false) := by
  have start : ∀ p ∈ read.zip statuses,
      depositTargetStatus state nextEpoch p.1.pubkey p.1.withdrawalCredentials = .ok p.2 := fun p
          member =>
    (facts.statusStart p member).resolve_right fun ⟨pq, _⟩ => Nat.not_le_of_lt before pq
  -- Each test reads the status at the start, which the facts give.
  have agree : ∀ (test : Bool × Bool → Bool) (g : Option (Bool × Bool) → Bool),
      (∀ status, g (some status) = test status) →
      selectByStatus test read statuses =
        read.filter fun deposit =>
          g (depositTargetStatus state nextEpoch deposit.pubkey
              deposit.withdrawalCredentials).toOption :=
    fun test g same => selectByStatus_eq_filter facts.statusesLength fun p member => by
      simp only [start p member, Except.toOption, same]
  refine ⟨?_, ?_, ?_⟩
  · rw [facts.used, agree _ (· == some (false, false)) fun _ => by simp]
  · rw [facts.appliedFilter, agree _ (· != some (true, false)) fun _ => by simp [bne]]
  · rw [facts.movedFilter, agree _ (· == some (true, false)) fun _ => by simp]

/-- The pending deposits of an epoch read a prefix of the queue, at most the limit per epoch.

They postpone those whose validator exits and is not withdrawn, at the point they read it.

Those tests are the ones at the start, unless from Izar no validator had the key then. -/
theorem processPendingDeposits_postponed
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- Some prefix, rest, applied state, new queue and churn carried witness the step.
    ∃ (read rest : List PendingDeposit) (next : BeaconState preset fork)
        (pending : PendingDeposits preset fork) (carried : Gwei)
        (statuses : List (Bool × Bool)),
      -- The epoch reads the prefix `read` of the queue, before `rest`.
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
        -- The postponed ones move to the end of the queue in order.
        --
        -- The two tests of a postponed deposit say that its validator exits and is not withdrawn.
        pending.data.toList = rest ++ selectByStatus (· == (true, false)) read statuses ∧
        -- The epoch reads at most the limit per epoch.
        read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        -- The two tests of each deposit read, against those at the start.
        statuses.length = read.length ∧
        (∀ p ∈ read.zip statuses,
          depositTargetStatus state (getCurrentEpoch state + 1) p.1.pubkey p.1.withdrawalCredentials
              = .ok p.2 ∨
            (.izar ≤ fork ∧
              depositTargetPosition state p.1.pubkey p.1.withdrawalCredentials = none)) ∧
        -- Each test is read on the state after the deposits applied before it.
        (∀ (i : Nat) (h : i < read.length) (hs : i < statuses.length), ∃ mid,
          (selectByStatus (· != (true, false)) (read.take i) (statuses.take i)).foldlM
              (applyPendingDeposit config checks) state = .ok mid ∧
            depositTargetStatus mid (getCurrentEpoch state + 1) read[i].pubkey
                read[i].withdrawalCredentials =
              .ok statuses[i]) ∧
        -- The epoch applies the other deposits read in order, from `state` to `next`.
        (selectByStatus (· != (true, false)) read statuses).foldlM
          (applyPendingDeposit config checks) state = .ok next ∧
        -- The state after is the state of those applied, with a new queue and new churn left over.
        after = { next with
          pendingDeposits := fun _ => pending
          depositBalanceToConsume := fun _ => carried } := by
  obtain ⟨nextEpoch, _, _, _, pass, pending, carried, added, _, _, _, passed, result,
    queue, _⟩ := processPendingDeposits_pass_writes computed
  -- The next epoch that the step computes is the wrapping sum, since the step succeeds.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  obtain ⟨read, _, _, statuses, facts⟩ := passPendingDeposits_applied passed
  have applies := facts.applies
  rw [facts.appliedFilter] at applies
  refine ⟨read, pass.1.rest, pass.1.state, pending, carried, statuses, facts.split, ?_,
    by simpa using facts.bounded, facts.statusesLength, facts.statusStart, facts.statusesAt,
    applies, result⟩
  rw [queue, ← facts.movedFilter]
  simp [facts.pushed]

/-- Before Izar, the pending deposits of an epoch read a prefix of the queue.

They postpone those whose validator, in the state before, exits and is not withdrawn. -/
theorem processPendingDeposits_postponed_of_lt_pq {electra : .pectra ≤ fork}
    (before : fork < .izar)
    (computed : processPendingDeposits config checks state electra = .ok after) :
    ∃ (read rest : List PendingDeposit) (next : BeaconState preset fork)
        (pending : PendingDeposits preset fork) (carried : Gwei),
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
        -- The postponed ones move to the end of the queue in order.
        --
        -- Withdrawn means withdrawable before the next epoch.
        pending.data.toList = rest ++ read.filter (fun deposit =>
          (depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey
              deposit.withdrawalCredentials).toOption ==
            some (true, false)) ∧
        read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        -- The two tests of each deposit read succeed.
        (∀ deposit ∈ read, ∃ status,
          depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey
              deposit.withdrawalCredentials = .ok status) ∧
        -- They apply the others in order.
        (read.filter fun deposit =>
            (depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey
                deposit.withdrawalCredentials).toOption !=
              some (true, false)).foldlM (applyPendingDeposit config checks) state = .ok next ∧
        -- The state after is the state of those applied, with a new queue and new churn left over.
        after = { next with
          pendingDeposits := fun _ => pending
          depositBalanceToConsume := fun _ => carried } := by
  obtain ⟨nextEpoch, _, _, _, pass, pending, carried, added, _, _, _, passed, result,
    queue, _⟩ := processPendingDeposits_pass_writes computed
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  obtain ⟨read, _, _, _, facts⟩ := passPendingDeposits_applied passed
  obtain ⟨-, appliedFilter, movedFilter⟩ := facts.filters_of_lt_pq before
  have applies := facts.applies
  rw [appliedFilter] at applies
  refine ⟨read, pass.1.rest, pass.1.state, pending, carried, facts.split, ?_,
    by simpa using facts.bounded, facts.statusOk, applies, result⟩
  rw [queue, ← movedFilter]
  simp [facts.pushed]

/-- Before Izar, an epoch postpones exactly the deposits read whose validator exits.

Those validators are not withdrawn. -/
theorem processPendingDeposits_postponed_epochs
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The fork is before Izar.
    (before : fork < .izar)
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- Some prefix, rest, applied state, new queue and churn carried witness the step.
    ∃ (read rest : List PendingDeposit) (next : BeaconState preset fork)
        (pending : PendingDeposits preset fork) (carried : Gwei),
      -- The epoch reads a prefix of the queue.
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
        -- It moves the postponed ones to the end of the queue in order.
        pending.data.toList = rest ++ read.filter (fun deposit =>
          -- The validator of a deposit is the first with its record key in the state before.
          (state.validators.data.find? (·.pubkey == validatorDepositRecordPubkey fork deposit.pubkey
              deposit.withdrawalCredentials)).any
            fun validator =>
            -- That validator has an exit epoch below `2^64 - 1`, the far future.
            --
            -- The far future: Phase 0 beacon chain specification, §Constants, Misc.
            validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
              -- That validator also has a withdrawable epoch above the current epoch.
              (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat) ∧
        -- The epoch reads at most the limit per epoch.
        read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        -- The epoch applies the other deposits read in order, from `state` to `next`.
        (read.filter fun deposit =>
            !(state.validators.data.find? (·.pubkey == validatorDepositRecordPubkey fork
              deposit.pubkey deposit.withdrawalCredentials)).any fun validator =>
              validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
                (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat).foldlM
          (applyPendingDeposit config checks) state = .ok next ∧
        -- The state after is the state of those applied, with a new queue and new churn left over.
        after = { next with
          pendingDeposits := fun _ => pending
          depositBalanceToConsume := fun _ => carried } := by
  -- The next epoch that the step computes is the current epoch plus one, with no overflow.
  obtain ⟨_, _, _, _, _, added, _⟩ := processPendingDeposits_pass computed
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
  have plusOne : (getCurrentEpoch state + 1).toNat = (getCurrentEpoch state).toNat + 1 :=
    toNat_add_of_lt added.1
  obtain ⟨read, rest, next, pending, carried, split, queue, bounded, statusOk, applies, record⟩ :=
    processPendingDeposits_postponed_of_lt_pq before computed
  -- Each filter reads the two tests of a deposit read, which succeed and give them in epochs.
  have tests : ∀ deposit ∈ read,
      ((depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey
          deposit.withdrawalCredentials).toOption ==
        some (true, false)) =
      ((state.validators.data.find? (·.pubkey == validatorDepositRecordPubkey fork deposit.pubkey
          deposit.withdrawalCredentials)).any fun
        validator =>
        validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
          (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat) := by
    intro deposit member
    obtain ⟨status, ok⟩ := statusOk deposit member
    rw [ok, depositTargetStatus_of_ok ok, plusOne]
    cases state.validators.data.find? (·.pubkey == validatorDepositRecordPubkey fork deposit.pubkey
        deposit.withdrawalCredentials) with
    | none => rfl
    | some validator =>
      rw [Bool.eq_iff_iff]
      simp only [Except.toOption, Option.any_some, beq_iff_eq, Option.some.injEq,
        Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true]
      omega
  refine ⟨read, rest, next, pending, carried, split, ?_, bounded, ?_, record⟩
  · rw [queue]
    congr 1
    exact List.filter_congr fun deposit member => tests deposit member
  · rw [← applies]
    congr 1
    exact List.filter_congr fun deposit member => by rw [bne, tests deposit member]

/-- The queue before splits into the deposits added, the deposits dropped, and the queue after. -/
theorem processPendingDeposits_partition
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The registry and the balances of `state` have one entry for each validator.
    (holds : BalancesMatch state) :
    -- Some deposits `added` and `dropped` witness the step.
    ∃ added dropped : List PendingDeposit,
      -- They, then the queue after, are a permutation of the queue before.
      (added ++ dropped ++ (after.pendingDeposits electra).data.toList).Perm
          (state.pendingDeposits electra).data.toList ∧
        -- Each deposit of `dropped` is droppable at `state`.
        (∀ deposit ∈ dropped, DepositDroppable config checks state deposit) ∧
        -- The sum of the balances rises by the amounts of `added`.
        balanceSum after = balanceSum state + pendingAmount added := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  obtain ⟨added, dropped, split, all, sum⟩ :=
    foldlM_applyPendingDeposit_partition run.applies holds
  refine ⟨added, dropped, ?_, all, sum⟩
  change (added ++ dropped ++ run.pending.data.toList).Perm _
  rw [run.split, run.pushed]
  -- The queue before is `read ++ rest`, and `read` holds `applied` and `postponed` together.
  refine (split.append_right _).trans ((List.perm_append_comm.append_left run.applied).trans ?_)
  rw [← List.append_assoc]
  exact run.perm.append_right run.rest

/-- If each deposit credits at most its amount, the balances plus the queue never rise. -/
theorem processPendingDeposits_total_le_of {electra : .pectra ≤ fork}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    -- Each deposit that the applicator credits raises the balances by at most its amount.
    (step : ∀ {s t : BeaconState preset fork} {deposit : PendingDeposit},
      applyOne s deposit = .ok t → balanceSum t ≤ balanceSum s + deposit.amount.toNat)
    (computed : processPendingDeposits config checks state electra applyOne = .ok after) :
    balanceSum after + pendingAmount (after.pendingDeposits electra).data.toList ≤
      balanceSum state + pendingAmount (state.pendingDeposits electra).data.toList := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have raised : balanceSum run.next ≤ balanceSum state + pendingAmount run.applied := by
    unfold pendingAmount
    exact foldlM_ok_le_add_sum balanceSum (·.amount.toNat) (fun _ _ _ ok => step ok) run.applies
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  change balanceSum run.next + pendingAmount run.pending.data.toList ≤ _
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts raised ⊢
  omega

/-- The pending deposits of an epoch never raise the balances plus the amounts in the queue. -/
theorem processPendingDeposits_total_le {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    balanceSum after + pendingAmount (after.pendingDeposits electra).data.toList ≤
      balanceSum state + pendingAmount (state.pendingDeposits electra).data.toList :=
  processPendingDeposits_total_le_of balanceSum_applyPendingDeposit_le computed

/-- A deposit waits when its slot is after `finalizedSlot`.

It also waits when `bridgeDepositsPending` holds and its slot is after the genesis slot.

It waits in no other case. -/
theorem depositWaits_eq_false_iff {finalizedSlot : Slot} {deposit : PendingDeposit} :
    depositWaits state finalizedSlot deposit = false ↔
      deposit.slot ≤ finalizedSlot ∧
        (bridgeDepositsPending state = true → deposit.slot ≤ GENESIS_SLOT) := by
  simp only [depositWaits, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, UInt64.not_lt]
  cases bridgeDepositsPending state <;> simp [and_comm]

/-- A deposit leaves the queue of an epoch only if its slot is at most `finalizedSlot`. -/
theorem processPendingDeposits_finalized
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {finalizedSlot : Slot}
    {deposit : PendingDeposit}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The slot `finalizedSlot` is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The queue after holds fewer copies of `deposit` than the queue before.
    (fewer : (after.pendingDeposits electra).data.toList.count deposit <
      (state.pendingDeposits electra).data.toList.count deposit) :
    -- The slot of `deposit` is at most `finalizedSlot`.
    deposit.slot ≤ finalizedSlot ∧
      -- While deposits of the old mechanism remain, that slot is at most the genesis slot.
      (bridgeDepositsPending state = true → deposit.slot ≤ GENESIS_SLOT) := by
  obtain ⟨_, _, _, waitSlot, pass, _, _, _, waitSlotOk, passed, _, _, queue, _⟩ :=
    processPendingDeposits_pass computed
  -- The pass waits for the first slot of the finalized epoch.
  obtain rfl : waitSlot = finalizedSlot :=
    Except.ok.inj ((mapError_ok_iff.mp waitSlotOk).symm.trans start)
  obtain ⟨read, _, moved, _, facts⟩ := passPendingDeposits_applied passed
  -- The queue after holds the deposits not reached, then some of those read.
  have kept : (after.pendingDeposits electra).data.toList = pass.1.rest ++ moved := by
    rw [queue]
    simpa using facts.pushed
  have before := congrArg (List.count deposit) facts.split
  rw [kept] at fewer
  simp only [List.count_append] at fewer before
  exact depositWaits_eq_false_iff.mp (facts.noneStop deposit (List.count_pos_iff.mp (by omega)))

/-- A ready first deposit that fits in the churn is applied, and the pass goes on with the rest. -/
private theorem passPendingDeposits_apply_head_of_fits {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei}
    {t : BeaconState preset fork} {d : PendingDeposit} {rest deposits : List PendingDeposit} {p}
    -- The stop test is false for `d`.
    (ready : stop d = false)
    -- The limit of pending deposits per epoch is not zero.
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The deposit `d` reaches no validator that exits or is withdrawn.
    (status : depositTargetStatus t nextEpoch d.pubkey d.withdrawalCredentials = .ok (false, false))
    -- The amount of `d` fits in the churn available.
    (fits : ¬ available < d.amount)
    -- The deposits are `d`, then `rest`.
    (head : deposits = d :: rest)
    -- The pass over the deposits, with no churn taken yet, gives `p`.
    (passed : passPendingDeposits config checks stop nextEpoch available t 0 0 #[] deposits =
      .ok p) :
    -- Applying `d` to `t` gives `v`.
    ∃ v p', applyPendingDeposit config checks t d = .ok v ∧
      -- The pass over `rest` from `v`, with the amount of `d` taken and one read, gives `p'`.
      passPendingDeposits config checks stop nextEpoch available v d.amount 1 #[] rest = .ok p' ∧
      -- The two passes end with the same result.
      p.1 = p'.1 := by
  have room' : ¬ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 0 := by omega
  subst deposits
  rw [passPendingDeposits] at passed
  cases applied : applyPendingDeposit config checks t d with
  | error =>
    simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      liftAccessor, liftArith, status, addChecked_zero_left, Except.mapError, bind,
      Except.bind, fits, applied, reduceCtorEq] at passed
  | ok v =>
    cases later :
        passPendingDeposits config checks stop nextEpoch available v d.amount 1 #[] rest with
    | error =>
      simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        liftAccessor, liftArith, status, addChecked_zero_left, Except.mapError, bind,
        Except.bind, fits, applied, Nat.zero_add, later, reduceCtorEq] at passed
    | ok p' =>
      simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        liftAccessor, liftArith, status, addChecked_zero_left, Except.mapError, bind,
        Except.bind, fits, applied, Nat.zero_add, later, pure, Except.pure, Except.ok.injEq]
        at passed
      exact ⟨v, p', rfl, later, congrArg Subtype.val passed.symm⟩

/-- A ready queue of one deposit that fits in the churn is applied, and the pass ends. -/
private theorem passPendingDeposits_single_of_fits {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei}
    {t v : BeaconState preset fork} {d : PendingDeposit} {deposits : List PendingDeposit}
    -- The stop test is false for `d`.
    (ready : stop d = false)
    -- The limit of pending deposits per epoch is not zero.
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The deposit `d` reaches no validator that exits or is withdrawn.
    (status : depositTargetStatus t nextEpoch d.pubkey d.withdrawalCredentials = .ok (false, false))
    -- The amount of `d` fits in the churn available.
    (fits : ¬ available < d.amount)
    -- Applying `d` to `t` gives `v`.
    (applied : applyPendingDeposit config checks t d = .ok v)
    -- The queue is `d` alone.
    (alone : deposits = [d]) :
    -- The pass, with no churn taken yet, succeeds.
    passPendingDeposits config checks stop nextEpoch available t 0 0 #[] deposits =
      -- It ends at `v` with no deposit left or postponed and `d.amount` used, short of the churn.
      .ok
        ⟨{ state := v
           rest := []
           postponed := #[]
           processed := d.amount
           churnReached := false },
          (by simp [alone])⟩ := by
  have room' : ¬ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 0 := by omega
  subst deposits
  rw [passPendingDeposits]
  simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    liftAccessor, liftArith, status, addChecked_zero_left, Except.mapError, bind,
    Except.bind, fits, pure, Except.pure, applied, passPendingDeposits]

/-- The pending deposits overflow when the churn carried and the churn of deposits reach `2^64`. -/
theorem processPendingDeposits_eq_error_of_available_overflow {electra : .pectra ≤ fork}
    {churn : Gwei}
    (rate : depositChurnLimitAtFork config state = .ok churn)
    (overflow : 2 ^ 64 ≤ (state.depositBalanceToConsume electra).toNat + churn.toNat) :
    processPendingDeposits config checks state electra =
      .error (.accessor (.arith .overflow)) := by
  have over : addChecked (state.depositBalanceToConsume electra) churn = .error .overflow :=
    addChecked_error_iff.mpr ⟨rfl, overflow⟩
  unfold processPendingDeposits
  -- The next epoch overflows first, or it fits and the churn available overflows.
  cases next : addChecked (getCurrentEpoch state) 1 with
  | error fault =>
    obtain ⟨rfl, -⟩ := addChecked_error_iff.mp next
    simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind]
  | ok _ => simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, rate, over]

/-- When an epoch succeeds, a ready deposit at the front that fits in the churn leaves the queue. -/
theorem processPendingDeposits_count_lt_of_head_fits
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {deposit : PendingDeposit} {rest : List PendingDeposit} {churn : Gwei}
    {finalizedSlot : Slot}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The queue is `deposit` at the front, then `rest`.
    (queue : (state.pendingDeposits electra).data.toList = deposit :: rest)
    -- The epoch reads at least one deposit.
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The deposit does not wait.
    (ready : depositWaits state finalizedSlot deposit = false)
    -- It reaches no validator, or the one it reaches neither exits nor is withdrawn.
    (active : depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey
      deposit.withdrawalCredentials = .ok (false, false))
    -- The churn of deposits is `churn`.
    (rate : depositChurnLimitAtFork config state = .ok churn)
    -- The deposit fits in the churn carried and `churn`.
    (fits : deposit.amount.toNat ≤ (state.depositBalanceToConsume electra).toNat + churn.toNat) :
    -- Applying the deposit to the state before the epoch succeeds.
    (∃ applied, applyPendingDeposit config checks state deposit = .ok applied) ∧
      -- Fewer copies of the deposit remain in the queue.
      (after.pendingDeposits electra).data.toList.count deposit <
        (state.pendingDeposits electra).data.toList.count deposit := by
  obtain ⟨nextEpoch, readChurn, available, readSlot, pass, next, readRate, budget, finalized,
    passed, -, -, queued, -⟩ := processPendingDeposits_pass computed
  -- The values that the step reads are those of the hypotheses.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at next
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (next.2.trans (toNat_add_of_lt next.1).symm)
  obtain rfl : readChurn = churn := Except.ok.inj (readRate.symm.trans rate)
  obtain rfl : readSlot = finalizedSlot :=
    Except.ok.inj ((mapError_ok_iff.mp finalized).symm.trans start)
  have added := (addChecked_ok_iff.mp (mapError_ok_iff.mp budget)).2
  have within : ¬ available < deposit.amount := by
    rw [UInt64.lt_iff_toNat_lt]
    omega
  obtain ⟨applied, later, computedApplied, computedLater, same⟩ :=
    passPendingDeposits_apply_head_of_fits ready room active within queue passed
  refine ⟨⟨applied, computedApplied⟩, ?_⟩
  -- The rest of the pass moves no more copies of the deposit than the rest of the queue holds.
  obtain ⟨_, _, _, _, facts⟩ := passPendingDeposits_applied computedLater
  have bound := facts.movedSublist.count_le deposit
  have split := congrArg (List.count deposit) facts.split
  rw [queued, same, queue]
  simp only [Array.toList_append, facts.pushed, List.nil_append, List.count_append,
    List.count_cons_self] at split ⊢
  omega

/-- A queue of one ready deposit that fits in the churn available ends empty. -/
theorem processPendingDeposits_eq_of_single_fits
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {deposit : PendingDeposit} {churn : Gwei} {finalizedSlot : Slot}
    {applied : BeaconState preset fork}
    -- The next epoch fits in 64 bits.
    (next : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The queue holds only `deposit`.
    (queue : (state.pendingDeposits electra).data.toList = [deposit])
    -- The epoch reads at least one deposit.
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The deposit does not wait.
    (ready : depositWaits state finalizedSlot deposit = false)
    -- It reaches no validator, or the one it reaches neither exits nor is withdrawn.
    (active : depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey
      deposit.withdrawalCredentials = .ok (false, false))
    -- The churn of deposits is `churn`.
    (rate : depositChurnLimitAtFork config state = .ok churn)
    -- The deposit fits in the churn carried and `churn`.
    (fits : deposit.amount.toNat ≤ (state.depositBalanceToConsume electra).toNat + churn.toNat)
    -- The sum of the churn carried and `churn` is below `2^64`.
    (sum : (state.depositBalanceToConsume electra).toNat + churn.toNat < 2 ^ 64)
    -- Applying the deposit to `state` gives `applied`.
    (applies : applyPendingDeposit config checks state deposit = .ok applied) :
    -- Some queue `pending` is empty.
    ∃ pending : PendingDeposits preset fork, pending.data = #[] ∧
      -- The epoch is the deposit applied, with the queue `pending` and no churn carried over.
      processPendingDeposits config checks state electra =
        .ok { applied with
          pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => 0 } := by
  have within : ¬ state.depositBalanceToConsume electra + churn < deposit.amount := by
    rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt sum]
    omega
  -- The pass applies the deposit, takes its amount of churn and reaches the end of the queue.
  have passed := passPendingDeposits_single_of_fits ready room active within applies queue
  unfold processPendingDeposits
  simp only [liftAccessor, liftArith, addChecked_of_lt (b := 1) next, rate, addChecked_of_lt sum,
    start, Except.mapError, bind, Except.bind, passed, Bool.false_eq_true, ↓reduceIte, pure,
    Except.pure]
  exact ⟨_, rfl, rfl⟩

end EthLib.Consensus
