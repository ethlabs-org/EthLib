module

public import EthLib.Consensus.Proofs.Transition.BoundKeySteps

/-!
# Proofs: late registrations

A validator that the upgrade to Izar left without a registered key has exited.

It may still register a key: its whole balance then moves to a pending deposit for the new key.

An epoch later turns that deposit into a validator, once the deposit is finalized.

* No ether is created or lost on the way.
  `LateRegistration.ether` and `processPendingDepositsIzar_ether` prove it.
* The new validator pays the execution address of the old one (`LateStakeOwned`).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## Ether -/

/-- Writing a balance replaces its old value in the sum of the balances. -/
private theorem balanceSum_putBalance (s : BeaconState preset fork) {i : Nat}
    (inside : i < s.balances.data.size) (v : Gwei) :
    balanceSum (s.putBalance i inside v) + s.balances.data[i].toNat = balanceSum s + v.toNat := by
  unfold balanceSum BeaconState.putBalance
  simp only [Array.toList_set, List.map_set]
  have := sum_set_add (l := s.balances.data.toList.map (·.toNat)) (i := i)
    (by simpa using inside) v.toNat
  simp only [List.getElem_map, Array.getElem_toList] at this
  exact this

/-- **A late registration moves the balance of the old validator to the queue, and no other ether.**

The balances and the queued amounts keep their sum. -/
theorem LateRegistration.ether {pq : .pq ≤ fork} {request : ValidatorPQRegistrationRequest}
    (run : LateRegistration state pq request after) :
    balanceSum after + pendingAmount
        (after.pendingDeposits (Nat.le_trans (by decide) pq)).data.toList =
      balanceSum state + pendingAmount
        (state.pendingDeposits (Nat.le_trans (by decide) pq)).data.toList := by
  obtain ⟨i, inside, pending, rfl, -, held, queue⟩ := run.after_eq
  have zeroed : balanceSum (state.putBalance i inside 0) + run.balance.toNat =
      balanceSum state := by
    have moved := balanceSum_putBalance state inside 0
    rw [held] at moved
    simpa using moved
  change balanceSum (state.putBalance i inside 0) + pendingAmount pending.data.toList = _
  rw [queue]
  simp only [Array.toList_push, pendingAmount, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, lateRegistrationDeposit]
  omega

/-- **From Izar the pending deposits of an epoch turn queued amounts into balances, one for one.**
-/
theorem processPendingDepositsIzar_ether {electra : .pectra ≤ fork}
    (matched : BalancesMatch state)
    (computed : processPendingDepositsIzar state electra = .ok after) :
    balanceSum after + pendingAmount (after.pendingDeposits electra).data.toList =
      balanceSum state + pendingAmount (state.pendingDeposits electra).data.toList := by
  obtain ⟨slot, applied, pending, -, fold, queue, rfl⟩ := processPendingDepositsIzar_ok computed
  have split := readyPendingDeposits_append (state := state) (electra := electra)
    (finalizedSlot := slot)
  have added : balanceSum applied = balanceSum state +
      pendingAmount (readyPendingDeposits state electra slot) := by
    clear queue split computed
    generalize readyPendingDeposits state electra slot = ready at fold
    induction ready generalizing state with
    | nil => cases fold; simp [pendingAmount]
    | cons d ready ih =>
      rw [List.foldlM_cons] at fold
      obtain ⟨next, ok, fold⟩ := bind_ok_iff.mp fold
      rw [ih (balancesMatch_addValidatorToRegistry ok matched) fold]
      simp [balanceSum, (addValidatorToRegistry_push ok matched).2, pendingAmount]
      omega
  change balanceSum applied + pendingAmount pending.data.toList = _
  rw [added, queue, ← split]
  simp only [pendingAmount, List.map_append, List.sum_append]
  omega

/-! ## The owner of late stake -/

/-- The credentials of a late registration name the address that it was given. -/
theorem depositExecutionAddress_lateRegistration (threshold : UInt16)
    (address : ExecutionAddress) :
    depositExecutionAddress (lateRegistrationCredentials threshold address) = address := by
  ext i inside
  simp only [depositExecutionAddress, credentialAddress, lateRegistrationCredentials,
    Vector.getElem_ofFn]
  rw [Vector.getElem_append, dite_eq_right (show ¬ i + 12 < 12 by omega)]
  simp

/-- The validator that a late registration's deposit creates pays the address of the old one.

It has the registered key.

The amount that its effective balance starts from is the old balance. -/
theorem LateRegistration.pendingValidator {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest} (run : LateRegistration state pq request after) :
    -- The deposit that the late registration queues.
    let deposit := lateRegistrationDeposit request
      (state.validators.data[run.position]'run.position.isLt).executionAddress run.balance
      state.slot
    -- The new validator pays the source address of the request.
    (pendingValidator preset fork deposit).executionAddress = request.sourceAddress ∧
      -- It has the key that the request registers.
      (pendingValidator preset fork deposit).xmssPubkey = pqKey request.pqData ∧
      -- The amount of the deposit is the old balance.
      deposit.amount = run.balance := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  refine ⟨?_, ?_, rfl⟩
  · simp only [EthLib.Consensus.pendingValidator, validatorOfDeposit, validatorOfRounded, izar,
      ↓reduceIte, lateRegistrationDeposit, depositExecutionAddress_lateRegistration]
    exact run.sender
  · simp only [EthLib.Consensus.pendingValidator, validatorOfDeposit, validatorOfRounded,
      lateRegistrationDeposit, requestXmssPubkey_requestPubkey]

/-- Each queued deposit belongs to a validator without a registered key, and pays its address.

That validator stays in the registry, so its address can be read there. -/
def LateStakeOwned (pq : .pq ≤ fork) (state : BeaconState preset fork) : Prop :=
  ∀ d ∈ (state.pendingDeposits (Nat.le_trans (by decide) pq)).data,
    ∃ (i : Nat) (v : Validator) (key : BLSPubkey), state.validators.data[i]? = some v ∧
      v.pubkey = requestPubkey (computeLegacyXmssPubkey key.bytes) ∧
      depositExecutionAddress d.withdrawalCredentials = v.executionAddress

/-- An owner in one state is an owner in a later one with the same records. -/
private theorem LateStakeOwned.carry {pq : .pq ≤ fork} (holds : LateStakeOwned pq state)
    (records : RecordKept state after) {d : PendingDeposit}
    (member : d ∈ (state.pendingDeposits (Nat.le_trans (by decide) pq)).data) :
    ∃ (i : Nat) (v : Validator) (key : BLSPubkey), after.validators.data[i]? = some v ∧
      v.pubkey = requestPubkey (computeLegacyXmssPubkey key.bytes) ∧
      depositExecutionAddress d.withdrawalCredentials = v.executionAddress := by
  obtain ⟨i, v, key, found, named, pays⟩ := holds d member
  obtain ⟨w, later, sameKey, sameAddress⟩ := records i v found
  exact ⟨i, w, key, later, sameKey.trans named, pays.trans sameAddress.symm⟩

theorem LateStakeOwned.of_queueKept {pq : .pq ≤ fork} (holds : LateStakeOwned pq state)
    (kept : QueueKept state after) : LateStakeOwned pq after := by
  intro d member
  rw [kept.load.2] at member
  exact holds.carry kept.records member

theorem LateStakeOwned.lateRegistration {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest} (holds : LateStakeOwned pq state)
    (run : LateRegistration state pq request after) : LateStakeOwned pq after := by
  have records : RecordKept state after := .of_validators run.validators_eq
  obtain ⟨_, _, pending, eq, -, -, queue⟩ := run.after_eq
  intro d member
  have member : d ∈ pending.data := by
    rw [eq] at member
    exact member
  rw [queue, Array.mem_push] at member
  rcases member with old | rfl
  · exact holds.carry records old
  · refine ⟨run.position.val, _, request.validatorPubkey, ?_, ?_,
      depositExecutionAddress_lateRegistration _ _⟩
    · rw [run.validators_eq]
      exact Array.getElem?_eq_getElem run.position.isLt
    · have found := run.found
      simp only [findValidatorByPubkey] at found
      simpa using (Array.findFinIdx?_eq_some_iff.mp found).1

theorem LateStakeOwned.processPendingDepositsIzar {pq : .pq ≤ fork} {electra : .pectra ≤ fork}
    (holds : LateStakeOwned pq state)
    (computed : processPendingDepositsIzar state electra = .ok after) :
    LateStakeOwned pq after := by
  have frame := processPendingDepositsIzar_frame computed
  obtain ⟨ready, split, -⟩ := frame.registry
  intro d member
  refine holds.carry (fun i v found => ⟨v, ?_, rfl, rfl⟩) ?_
  · rw [frame.getElem? (Array.getElem?_eq_some_iff.mp found).1]
    exact found
  · rw [← Array.mem_toList_iff, ← split]
    exact List.mem_append_right _ (Array.mem_toList_iff.mpr member)

/-- **Each validator that an epoch adds from Izar pays the address of a validator before it.**

That older validator has the derived key of an unregistered validator, and gave up its balance. -/
theorem LateStakeOwned.added {pq : .pq ≤ fork} {electra : .pectra ≤ fork}
    -- Each queued deposit of `state` pays the address of a validator with a derived key.
    (holds : LateStakeOwned pq state)
    -- The pending-deposits step of Izar takes `state` to `after`.
    (computed : Consensus.processPendingDepositsIzar state electra = .ok after)
    {i : Nat} {w : Validator}
    -- The validator `w` at `i` of `after` is new.
    (new : state.validators.data.size ≤ i) (found : after.validators.data[i]? = some w) :
    -- Some validator `v` is at an index `j` of `state`.
    ∃ (j : Nat) (v : Validator) (key : BLSPubkey), state.validators.data[j]? = some v ∧
      -- Its key is the one that the upgrade derives from some BLS key.
      v.pubkey = requestPubkey (computeLegacyXmssPubkey key.bytes) ∧
      -- The new validator pays the address of `v`.
      w.executionAddress = v.executionAddress := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨ready, split, registry⟩ := (processPendingDepositsIzar_frame computed).registry
  rw [registry, Array.getElem?_append_right new] at found
  obtain ⟨d, member, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp (Array.mem_of_getElem? found))
  obtain ⟨j, v, key, atOld, named, pays⟩ := holds d (by
    rw [← Array.mem_toList_iff, ← split]
    exact List.mem_append_left _ member)
  refine ⟨j, v, key, atOld, named, ?_⟩
  simp only [EthLib.Consensus.pendingValidator, validatorOfDeposit, validatorOfRounded, izar,
    ↓reduceIte]
  exact pays

theorem LateStakeOwned.processBlock {pq : .pq ≤ fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (holds : LateStakeOwned pq state)
    (computed : processBlock config checks engine state block = .ok after) :
    LateStakeOwned pq after :=
  processBlock_of_pq pq (fun s t => LateStakeOwned pq s → LateStakeOwned pq t)
    (fun one two holds => two (one holds)) (fun kept holds => holds.of_queueKept kept)
    (fun run holds => holds.lateRegistration run) computed holds

theorem LateStakeOwned.advanceSlot {pq : .pq ≤ fork} (holds : LateStakeOwned pq state)
    (computed : advanceSlot config checks state = .ok after) : LateStakeOwned pq after :=
  advanceSlot_of_pq pq (fun s t => LateStakeOwned pq s → LateStakeOwned pq t)
    (fun one two holds => two (one holds)) (fun kept holds => holds.of_queueKept kept)
    (fun _ ok holds => holds.processPendingDepositsIzar ok) (fun _ _ holds => holds) computed holds

end EthLib.Consensus
