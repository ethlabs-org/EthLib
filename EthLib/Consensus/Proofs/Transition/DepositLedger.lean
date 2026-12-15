module

public import EthLib.Consensus.Proofs.Transition.DepositBinding
public import EthLib.Consensus.Proofs.Transition.BoundKeySteps
import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades

/-!
# Proofs: the ledger of a deposit from PQ

From PQ a deposit amount is credited to a balance, or it is lost in one of four cases.

(a) A deposit request that names a BLS key changes nothing (`processDepositRequest`).

(b) So does a request whose key has a preregistration with other credentials or VRF root.

(c) The pass drops a deposit with BLS credentials whose key no validator holds when it applies it.

(d) The upgrade removes a pending deposit that names an XMSS key for no validator.

The spec is pq-orbit b4a00e5ab: `process_deposit_request` (pq/beacon-chain.md:2530–2556).

It is also `apply_pending_deposit` (1963–1997) and `process_pending_deposits` (2004–2051).

At the upgrade it is `compute_pending_deposits` (pq/fork.md:204–228).

Every other deposit that the pass applies is credited to a validator.

It tops up the first validator that holds its key, or it creates a validator with its amount.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## (a) and (b): the deposit requests -/

/-- The VRF root that a deposit request supplies: the first 36 bytes of its signature. -/
def requestVrfRoot (request : DepositRequest) : Vector UInt8 36 :=
  Vector.ofFn fun i : Fin 36 => request.signature[i.val]

/-- The deposit that a request appends to the queue, at the slot of the state. -/
def requestedDeposit (state : BeaconState preset fork) (request : DepositRequest) :
    PendingDeposit :=
  ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature, state.slot⟩

/-- The two cases in which a deposit request from PQ changes nothing.

(a) It names a BLS key.

(b) The preregistration of its key has other credentials or another VRF root. -/
def DepositRequestRejected (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : DepositRequest) : Prop :=
  isLegacyPubkey request.pubkey.bytes = true ∨
    ∃ entry, (state.validatorPreregistrations pq).data.find? (·.pubkey ==
        computeValidatorDepositPubkey request.pubkey.bytes request.withdrawalCredentials) =
          some entry ∧
      (request.withdrawalCredentials ≠ entry.withdrawalCredentials ∨
        requestVrfRoot request ≠ entry.vrfRoot)

private theorem preregistrationMatches_eq_false_iff {entry : ValidatorPreregistration}
    {request : DepositRequest} :
    preregistrationMatches entry request = false ↔
      (request.withdrawalCredentials ≠ entry.withdrawalCredentials ∨
        requestVrfRoot request ≠ entry.vrfRoot) := by
  simp only [preregistrationMatches, requestVrfRoot, Bool.and_eq_false_iff, beq_eq_false_iff_ne]

/-- **From PQ a deposit request is rejected and changes nothing, or appends exactly its deposit.**

It is rejected in exactly the two cases of `DepositRequestRejected`, (a) and (b).

Otherwise the queue gains exactly the deposit of the request, with the request's amount.

The preregistration of its key, if any, is removed, and the registry and balances stay.

A queue at its limit is an error, so it gives no state after. -/
theorem processDepositRequest_pq_cases (electra : .pectra ≤ fork) (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    (after = state ∧ DepositRequestRejected state pq request) ∨
      (¬ DepositRequestRejected state pq request ∧
        (after.pendingDeposits electra).data.toList =
          (state.pendingDeposits electra).data.toList ++ [requestedDeposit state request] ∧
        (after.validatorPreregistrations pq).data =
          (state.validatorPreregistrations pq).data.filter (·.pubkey !=
            computeValidatorDepositPubkey request.pubkey.bytes request.withdrawalCredentials) ∧
        after.validators = state.validators ∧ after.balances = state.balances) := by
  have kept (s : BeaconState preset fork) :
      recordDepositRequestsStart s request.index = s :=
    recordDepositRequestsStart_of_fusaka (Nat.le_trans (by decide) pq)
  have run := (processDepositRequest_success_iff electra request).mp computed
  simp only [pq, ↓reduceDIte, kept] at run
  cases legacy : isLegacyPubkey request.pubkey.bytes
  · simp only [legacy, Bool.false_eq_true, ↓reduceIte] at run
    cases found : (state.validatorPreregistrations pq).data.find? (·.pubkey ==
        computeValidatorDepositPubkey request.pubkey.bytes request.withdrawalCredentials) with
    | none =>
      simp only [found] at run
      obtain ⟨pending, appended, rfl⟩ := run
      refine .inr ⟨?_, ?_, ?_, rfl, rfl⟩
      · rintro (bls | ⟨entry, some, -⟩)
        · exact absurd (legacy.symm.trans bls) (by decide)
        · exact absurd (found.symm.trans some) (by simp)
      · simp [appendWithinLimit_data appended, requestedDeposit]
      · -- No preregistration has the key, so the filter keeps every one.
        refine (Array.filter_eq_self.mpr fun entry member => ?_).symm
        have absent := Array.find?_eq_none.mp found entry member
        simpa using absent
    | some entry =>
      simp only [found] at run
      cases matched : preregistrationMatches entry request
      · simp only [matched, Bool.false_eq_true, ↓reduceIte] at run
        exact .inl ⟨run.symm, .inr ⟨entry, found, preregistrationMatches_eq_false_iff.mp matched⟩⟩
      · simp only [matched, ↓reduceIte] at run
        obtain ⟨pending, appended, rfl⟩ := run
        refine .inr ⟨?_, ?_, rfl, rfl, rfl⟩
        · rintro (bls | ⟨other, some, differs⟩)
          · exact absurd (legacy.symm.trans bls) (by decide)
          · rw [found, Option.some.injEq] at some
            subst some
            rw [← preregistrationMatches_eq_false_iff, matched] at differs
            cases differs
        · simp [appendWithinLimit_data appended, requestedDeposit]
  · simp only [legacy, ↓reduceIte] at run
    exact .inl ⟨run.symm, .inl legacy⟩

/-- **From PQ a deposit request changes nothing exactly in the cases (a) and (b).** -/
theorem processDepositRequest_pq_unchanged_iff (electra : .pectra ≤ fork) (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    after = state ↔ DepositRequestRejected state pq request := by
  rcases processDepositRequest_pq_cases electra pq computed with ⟨same, rejected⟩ |
    ⟨accepted, queue, -⟩
  · exact ⟨fun _ => rejected, fun _ => same⟩
  · refine ⟨fun same => ?_, fun rejected => absurd rejected accepted⟩
    rw [same] at queue
    have := congrArg List.length queue
    simp at this

/-! ## (c): the pass over the pending deposits -/

/-- A pending deposit from PQ is credited by the step from `state` to `after`.

It tops up the first validator that holds its key.

Or it creates a validator with its credentials and key, whose balance is its amount. -/
inductive PqDepositCredited (state : BeaconState preset fork) (deposit : PendingDeposit)
    (after : BeaconState preset fork) : Prop where
  /-- The first validator with the key of the deposit gains its amount. -/
  | topUp (position : Nat) (index : ValidatorIndex)
      (found : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials =
        some position)
      (converted : index.toNat = position)
      (raised : increaseBalance state index deposit.amount = .ok after)
  /-- No validator holds its key, its credentials are not BLS ones, and it adds a validator. -/
  | created (validator : Validator)
      (new : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none)
      (notBls : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
      (validators : after.validators.data = state.validators.data.push validator)
      (balances : after.balances.data = state.balances.data.push deposit.amount)
      (key : validator.pubkey =
        validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials)
      (credentials : validator.withdrawalCredentials = deposit.withdrawalCredentials)

/-- Case (c), at the state where the pass applies the deposit.

No validator holds the key of the deposit, and its credentials are BLS ones. -/
def PqDepositLost (state : BeaconState preset fork) (deposit : PendingDeposit) : Prop :=
  depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none ∧
    deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]

/-- A credited deposit is not in case (c) at the state it is applied to. -/
theorem PqDepositCredited.not_lost {state after : BeaconState preset fork}
    {deposit : PendingDeposit} (credited : PqDepositCredited state deposit after) :
    ¬ PqDepositLost state deposit := by
  rintro ⟨new, bls⟩
  cases credited with
  | topUp _ _ found => rw [new] at found; cases found
  | created _ _ notBls => exact notBls bls

/-- A credited deposit adds exactly its amount to the sum of the balances. -/
theorem PqDepositCredited.balanceSum {state after : BeaconState preset fork}
    {deposit : PendingDeposit} (credited : PqDepositCredited state deposit after) :
    balanceSum after = balanceSum state + deposit.amount.toNat := by
  cases credited with
  | topUp _ _ _ _ raised => exact balanceSum_increaseBalance raised
  | created _ _ _ _ balances => simp [Consensus.balanceSum, balances]

/-- **From PQ a pending deposit is credited, or it is in case (c) and changes nothing.**

Case (c) is judged at the state the deposit is applied to.

That needs one balance for each validator. -/
theorem applyPendingDeposit_pq_outcome (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    {deposit : PendingDeposit} (matched : BalancesMatch state)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    PqDepositCredited state deposit after ∨ (after = state ∧ PqDepositLost state deposit) := by
  cases located : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials with
  | some position =>
    obtain ⟨index, converted, raised⟩ := applyPendingDeposit_known_increase located computed
    exact .inl (.topUp position index located converted raised)
  | none =>
    by_cases bls : deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
    · rw [applyPendingDeposit_of_blsCredentials (Nat.le_trans (by decide) pq) located bls]
        at computed
      cases computed
      exact .inr ⟨rfl, located, bls⟩
    obtain ⟨added, addedOk, ⟨-, rfl⟩ |
        ⟨-, index, validator, withdrawable, position, read, -, written⟩⟩ :=
      applyPendingDeposit_new_pq pq located bls computed
    · obtain ⟨validators, balances⟩ := addValidatorToRegistry_push addedOk matched
      exact .inl (.created _ located bls validators balances rfl rfl)
    · obtain ⟨pushed, balances, -⟩ := exitAtOnce_spec addedOk position read written
      have addedBalances := (addValidatorToRegistry_push addedOk matched).2
      exact .inl (.created _ located bls pushed (by rw [balances]; exact addedBalances) rfl rfl)

/-- The deposits that a fold from PQ applies, each credited or lost, with the lost ones.

Each step is judged at the state that the deposits before it reach. -/
inductive PqDepositsTrace : BeaconState preset fork → List PendingDeposit →
    BeaconState preset fork → List PendingDeposit → Prop where
  | nil (state : BeaconState preset fork) : PqDepositsTrace state [] state []
  | credited {state middle after : BeaconState preset fork} {deposit : PendingDeposit}
      {deposits lost : List PendingDeposit} (credit : PqDepositCredited state deposit middle)
      (rest : PqDepositsTrace middle deposits after lost) :
      PqDepositsTrace state (deposit :: deposits) after lost
  | lost {state after : BeaconState preset fork} {deposit : PendingDeposit}
      {deposits lost : List PendingDeposit} (dropped : PqDepositLost state deposit)
      (rest : PqDepositsTrace state deposits after lost) :
      PqDepositsTrace state (deposit :: deposits) after (deposit :: lost)

/-- The lost deposits of a trace are some of its deposits, in order. -/
theorem PqDepositsTrace.sublist {state after : BeaconState preset fork}
    {deposits lost : List PendingDeposit} (trace : PqDepositsTrace state deposits after lost) :
    lost.Sublist deposits := by
  induction trace with
  | nil => exact List.Sublist.slnil
  | credited _ _ ih => exact ih.cons _
  | lost _ _ ih => exact ih.cons_cons _

/-- Along a trace, the balances gain the amounts of the deposits, less those of the lost ones. -/
theorem PqDepositsTrace.balanceSum {state after : BeaconState preset fork}
    {deposits lost : List PendingDeposit} (trace : PqDepositsTrace state deposits after lost) :
    balanceSum after + pendingAmount lost = balanceSum state + pendingAmount deposits := by
  induction trace with
  | nil => rfl
  | credited credit _ ih =>
    have step := credit.balanceSum
    simp only [pendingAmount, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | lost _ _ ih =>
    simp only [pendingAmount, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- From PQ a fold of pending deposits is a trace, given one balance for each validator. -/
theorem foldlM_applyPendingDeposit_pqTrace (pq : .pq ≤ fork) :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset fork},
      deposits.foldlM (applyPendingDeposit config checks) state = .ok after →
      BalancesMatch state → ∃ lost, PqDepositsTrace state deposits after lost
  | [], _, _, computed, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], .nil _⟩
  | deposit :: rest, state, after, computed, holds => by
    simp only [List.foldlM_cons, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i next applied
    obtain ⟨lost, trace⟩ :=
      foldlM_applyPendingDeposit_pqTrace pq computed ((applyPendingDeposit_kept applied).1 holds)
    rcases applyPendingDeposit_pq_outcome pq holds applied with credit | ⟨rfl, dropped⟩
    · exact ⟨lost, .credited credit trace⟩
    · exact ⟨deposit :: lost, .lost dropped trace⟩

/-- **From PQ the pass falls short of conserving deposits by exactly the deposits of case (c).**

The epoch reads a prefix of the queue, applies some of it in order and postpones the rest.

The new queue is the deposits not read, in order, then the postponed ones, in order.

Each applied deposit is credited, or it is in case (c) at the state the pass applies it to.

The balances plus the queue fall by exactly the amounts of the deposits of case (c).

That needs one balance for each validator (`BalancesMatch`). -/
theorem processPendingDeposits_pq_ledger (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork} (matched : BalancesMatch state)
    (computed : processPendingDeposits config checks state electra = .ok after) :
    ∃ run : PendingDepositsRun config checks state electra, after = run.result ∧
      ∃ lost, PqDepositsTrace state run.applied run.next lost ∧
        balanceSum after + pendingAmount (after.pendingDeposits electra).data.toList +
            pendingAmount lost =
          balanceSum state + pendingAmount (state.pendingDeposits electra).data.toList := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  obtain ⟨lost, trace⟩ := foldlM_applyPendingDeposit_pqTrace pq run.applies matched
  refine ⟨run, rfl, lost, trace, ?_⟩
  have sum := trace.balanceSum
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  change balanceSum run.next + pendingAmount run.pending.data.toList + pendingAmount lost = _
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts sum ⊢
  omega

/-- **Control: case (c) is judged when the pass applies the deposit, not at the start.**

Take two deposits that name one XMSS key that no validator holds.

The first has credentials other than BLS ones, and the second has BLS credentials.

At the start the second is in case (c).

The first creates the validator of the key, and the second then tops it up.

So applying both in turn credits the second, although it was in case (c) at the start.

The control assumes the two applies succeed; it builds no successful pass that applies both. -/
theorem applyPendingDeposit_lost_judgedWhenApplied (pq : .pq ≤ fork)
    {state middle after : BeaconState preset fork} {first second : PendingDeposit}
    (matched : BalancesMatch state)
    (xmss : isLegacyPubkey first.pubkey.bytes = false) (samePubkey : second.pubkey = first.pubkey)
    (new : depositTargetPosition state first.pubkey first.withdrawalCredentials = none)
    (notBls : first.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    (bls : second.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0])
    (applied : applyPendingDeposit config checks state first = .ok middle)
    (credited : applyPendingDeposit config checks middle second = .ok after) :
    PqDepositLost state second ∧ ¬ PqDepositLost middle second ∧
      PqDepositCredited middle second after := by
  -- The key of an XMSS-named deposit does not read the credentials.
  have sameKey : ∀ s : BeaconState preset fork,
      depositTargetPosition s second.pubkey second.withdrawalCredentials =
        depositTargetPosition s first.pubkey first.withdrawalCredentials := by
    intro s
    simp only [depositTargetPosition, validatorDepositRecordPubkey, pq, ↓reduceIte,
      computeValidatorDepositPubkey, xmss, samePubkey, Bool.false_eq_true]
  have startLost : PqDepositLost state second := ⟨(sameKey state).trans new, bls⟩
  have middleMatched := (applyPendingDeposit_kept applied).1 matched
  rcases applyPendingDeposit_pq_outcome pq middleMatched credited with credit | ⟨-, lost⟩
  · exact ⟨startLost, credit.not_lost, credit⟩
  · -- The first deposit added a validator with its key, which the second finds.
    exfalso
    rcases applyPendingDeposit_pq_outcome pq matched applied with created | ⟨-, -, firstBls⟩
    · cases created with
      | topUp _ _ found => rw [new] at found; cases found
      | created validator _ _ validators _ key =>
        have found := lost.1
        have absent := new
        unfold depositTargetPosition at absent
        rw [sameKey, depositTargetPosition, validators, Array.findIdx?_push, absent] at found
        simp [key] at found
    · exact notBls firstBls

/-! ## (d): the upgrade -/

/-- **The upgrade to PQ raises no balance sum, and removes from the queue only case (d).**

Its registration pass moves a consolidated source's balance to its target, or moves nothing.

So the sum of the balances does not rise; this line keeps the merge, which pq-ring removed.

The pending amounts after it, plus those of the deposits it removes, are those before it.

It removes exactly the deposits that name an XMSS key for no validator (`keptAtPqUpgrade`).

The deposits it keeps stay in order (`computePendingDepositsWith_kept`).

Each keeps its credentials, amount, signature and slot. -/
theorem upgradeToPq_depositLedger {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    balanceSum post ≤ balanceSum pre ∧
      pendingAmount (post.pendingDeposits (by decide)).data.toList +
          pendingAmount ((pre.pendingDeposits (by decide)).data.toList.filter
            fun deposit => !keptAtPqUpgrade pre deposit) =
        pendingAmount (pre.pendingDeposits (by decide)).data.toList ∧
      ∀ deposit, keptAtPqUpgrade pre deposit = false ↔
        deposit.pubkey ∉ validatorKeys pre ∧ isLegacyPubkey deposit.pubkey.bytes = false := by
  refine ⟨?_, upgradeToPq_pendingAmount ok, fun _ => keptAtPqUpgrade_eq_false_iff⟩
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  have balances := upgradeToPq_balances ok merge
  have lowered := (mergeConsolidationRegistrations_within merge).2
  have filtered : balanceSum (removeUnfinalizedPqRegistrations pre) = balanceSum pre := rfl
  unfold balanceSum at lowered filtered ⊢
  rw [balances]
  exact filtered ▸ lowered

/-! ## Postponed deposits hold the queue

From Electra the pass postpones a deposit whose validator exits and is not yet withdrawable.

It moves that deposit to the end of the queue.

It counts that deposit towards `MAX_PENDING_DEPOSITS_PER_EPOCH`.

So a front of postponed deposits uses up the reads of a pass without crediting anything.

The results of this section hold for the Electra pass and every later one (`.pectra ≤ fork`). -/

/-- The validator that a deposit reaches at a state exits and is not yet withdrawable.

Withdrawable is read at the epoch after the current one.

It is the first validator with the record key of the deposit. -/
def ReachesExitedValidator (state : BeaconState preset fork) (deposit : PendingDeposit) : Prop :=
  ∃ validator, state.validators.data.find? (·.pubkey ==
      validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials) =
        some validator ∧
    validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
    (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat

/-- A deposit to a validator that exits and is not withdrawable has the status of a postponed one.
-/
theorem ReachesExitedValidator.status {state : BeaconState preset fork} {deposit : PendingDeposit}
    (exited : ReachesExitedValidator state deposit) {nextEpoch : Epoch}
    (next : nextEpoch.toNat = (getCurrentEpoch state).toNat + 1) {status : Bool × Bool}
    (read : depositTargetStatus state nextEpoch deposit.pubkey deposit.withdrawalCredentials =
      .ok status) :
    status = (true, false) := by
  obtain ⟨validator, found, set, waiting⟩ := exited
  rw [depositTargetStatus_of_ok read, found]
  have bound := validator.exitEpoch.toNat_lt
  have far : validator.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
    set (UInt64.toNat_inj.mp (same.trans rfl))
  simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- The pass that a run of `passPendingDeposits` gives, without the bound on its sizes. -/
private theorem passValue_ok {ε : Type} {P : PendingDepositsPass preset fork → Prop}
    {computed : Except ε (Subtype P)} {pass : Subtype P} (ok : computed = .ok pass) :
    computed.map Subtype.val = .ok pass.1 := by
  rw [ok]
  rfl

/-- A pass reads a front of postponed deposits and moves each to the end of the queue.

It applies none of them, so the state it reads stays, and each read counts towards the limit.

It then continues at the deposit after that front. -/
theorem passPendingDeposits_skipPostponed {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} {state : BeaconState preset fork}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)} :
    ∀ {front tail : List PendingDeposit} {processed : Gwei} {count : Nat}
      {postponed : Array PendingDeposit} {result : PendingDepositsPass preset fork},
      count + front.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat →
      (∀ deposit ∈ front, stop deposit = false ∧ ∀ status, depositTargetStatus state nextEpoch
          deposit.pubkey deposit.withdrawalCredentials = .ok status → status = (true, false)) →
      (passPendingDeposits config checks stop nextEpoch available state processed count postponed
          (front ++ tail) applyOne).map Subtype.val = .ok result →
      (passPendingDeposits config checks stop nextEpoch available state processed
          (count + front.length) (postponed ++ front.toArray) tail applyOne).map Subtype.val =
        .ok result
  | [], tail, processed, count, postponed, result, _, _, computed => by
    rw [show postponed ++ ([] : List PendingDeposit).toArray = postponed by simp,
      List.length_nil, Nat.add_zero]
    exact computed
  | deposit :: front, tail, processed, count, postponed, result, room, each, computed => by
    obtain ⟨notStop, status⟩ := each deposit List.mem_cons_self
    have notFull : ¬ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ count := by
      simp only [List.length_cons] at room
      omega
    rw [List.cons_append] at computed
    simp only [passPendingDeposits, notStop, notFull, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at computed
    cases read : depositTargetStatus state nextEpoch deposit.pubkey deposit.withdrawalCredentials
      with
    | error _ => simp [read, liftAccessor, Except.mapError, Except.map] at computed
    | ok value =>
      obtain rfl := status value read
      simp only [read, liftAccessor, Except.mapError, Bool.false_eq_true, ↓reduceIte] at computed
      split at computed
      · cases computed
      rename_i next nextOk
      simp only [pure, Except.pure, Except.map, Except.ok.injEq] at computed
      subst computed
      have rest := passPendingDeposits_skipPostponed
        (by simp only [List.length_cons] at room; omega)
        (fun other member => each other (List.mem_cons_of_mem _ member)) (passValue_ok nextOk)
      have counted : count + (deposit :: front).length = count + 1 + front.length := by
        simp only [List.length_cons]
        omega
      have moved : postponed ++ (deposit :: front).toArray = postponed.push deposit ++
          front.toArray :=
        Array.toList_inj.mp (by simp)
      rw [counted, moved]
      exact rest

/-- A pass that has read `MAX_PENDING_DEPOSITS_PER_EPOCH` deposits stops, with nothing more done.
-/
theorem passPendingDeposits_of_full {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available processed : Gwei} {state : BeaconState preset fork} {count : Nat}
    {postponed : Array PendingDeposit} {deposits : List PendingDeposit}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)} {result : PendingDepositsPass preset fork}
    (full : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ count)
    (computed : (passPendingDeposits config checks stop nextEpoch available state processed count
      postponed deposits applyOne).map Subtype.val = .ok result) :
    result = ⟨state, deposits, postponed, processed, false⟩ := by
  cases deposits with
  | nil =>
    simp only [passPendingDeposits, pure, Except.pure, Except.map, Except.ok.injEq] at computed
    exact computed.symm
  | cons deposit rest =>
    simp only [passPendingDeposits, full, decide_true, Bool.or_true, ↓reduceIte, pure,
      Except.pure, Except.map, Except.ok.injEq] at computed
    exact computed.symm

/-- **A full front of postponed deposits moves to the end of the queue, and nothing else happens.**

Take a queue whose first `MAX_PENDING_DEPOSITS_PER_EPOCH` deposits are finalized.

Each of them reaches a validator that exits and is not yet withdrawable.

The epoch then credits nothing: the registry and the balances stay.

The new queue is the rest of the queue, in order, then that front, in order.

No churn carries over to the next epoch. -/
theorem processPendingDeposits_postponedFront {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork} {front tail : List PendingDeposit}
    (queue : (state.pendingDeposits electra).data.toList = front ++ tail)
    (full : front.length = preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (finalized : ∀ deposit ∈ front, ∀ slot,
      computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok slot →
        depositWaits state slot deposit = false)
    (exited : ∀ deposit ∈ front, ReachesExitedValidator state deposit)
    (computed : processPendingDeposits config checks state electra = .ok after) :
    after.validators = state.validators ∧ after.balances = state.balances ∧
      (after.pendingDeposits electra).data.toList = tail ++ front ∧
      after.depositBalanceToConsume electra = 0 := by
  obtain ⟨nextEpoch, _, _, finalizedSlot, pass, queueAfter, carry, nextOk, _, _, slotOk, passed,
    rfl, pending, carried⟩ := processPendingDeposits_pass_writes computed
  have next : nextEpoch.toNat = (getCurrentEpoch state).toNat + 1 := by
    have sum := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
    simpa only [UInt64.toNat_one] using sum
  have mapped := passValue_ok passed
  generalize value : pass.1 = result at mapped
  rw [queue] at mapped
  have rest := passPendingDeposits_skipPostponed (by omega)
    (fun deposit member => ⟨finalized deposit member _ (mapError_ok_iff.mp slotOk),
      fun _ read => (exited deposit member).status next read⟩) mapped
  have shape := passPendingDeposits_of_full (by omega) rest
  subst shape
  rw [value] at pending carried
  have carriedZero : carry = 0 := UInt64.toNat_inj.mp (by simpa using carried)
  refine ⟨rfl, rfl, ?_, carriedZero⟩
  change queueAfter.data.toList = _
  rw [pending]
  simp

/-- **The position of a deposit behind postponed ones.**

Take a deposit at position `q` of the queue, and `M = MAX_PENDING_DEPOSITS_PER_EPOCH`.

Run `n` successful passes, with `n * M ≤ q`.

The premise `appended` is that between two passes the queue only grows at its end.

For PQ blocks and the PQ epoch stages other than the pass, `DepositsKept` gives that.

Suppose that at each pass the first `M` deposits are finalized and postponed.

That is, they reach validators that exit and are not yet withdrawable.

Then each pass moves the deposit `M` places closer to the front, and no closer.

After `n` passes it is at position `q - n * M`.

With `n = q / M` and `M > 0`, it is at position `q % M`, within the next pass's read limit.

This is a position, not processing in a given epoch.

If the remaining prefix is still postponed, the pass reduces to the target and its tail.

`passPendingDeposits_skipPostponed` gives that reduction.

Processing still depends on the stop checks: finality, the bridge before Fulu, and the churn. -/
theorem processPendingDeposits_postponedDelay {electra : .pectra ≤ fork}
    (states mids : Nat → BeaconState preset fork) (passes : Nat)
    (computed : ∀ j < passes,
      processPendingDeposits config checks (states j) electra = .ok (mids j))
    (appended : ∀ j < passes, ∃ added : List PendingDeposit,
      ((states (j + 1)).pendingDeposits electra).data.toList =
        ((mids j).pendingDeposits electra).data.toList ++ added)
    (finalized : ∀ j < passes, ∀ deposit ∈ ((states j).pendingDeposits electra).data.toList.take
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat, ∀ slot,
      computeStartSlotAtEpoch preset (states j).finalizedCheckpoint.epoch = .ok slot →
        depositWaits (states j) slot deposit = false)
    (exited : ∀ j < passes, ∀ deposit ∈ ((states j).pendingDeposits electra).data.toList.take
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat, ReachesExitedValidator (states j) deposit)
    {deposit : PendingDeposit} {ahead behind : List PendingDeposit}
    (start : ((states 0).pendingDeposits electra).data.toList = ahead ++ deposit :: behind)
    (deep : passes * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ ahead.length) :
    ∃ ahead' behind', ((states passes).pendingDeposits electra).data.toList =
        ahead' ++ deposit :: behind' ∧
      ahead'.length = ahead.length - passes * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  -- Each pass before the last moves the deposit forward by exactly `M`.
  suffices each : ∀ j ≤ passes, ∃ ahead' behind',
      ((states j).pendingDeposits electra).data.toList = ahead' ++ deposit :: behind' ∧
        ahead'.length = ahead.length - j * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat from
    each passes (Nat.le_refl _)
  intro j
  induction j with
  | zero => exact fun _ => ⟨ahead, behind, start, by simp⟩
  | succ j ih =>
    intro within
    obtain ⟨ahead', behind', queue, length⟩ := ih (Nat.le_of_succ_le within)
    have room : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ ahead'.length := by
      have bound := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat within
      rw [Nat.succ_mul] at bound
      rw [length]
      generalize j * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = done at bound ⊢
      generalize passes * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = total at bound deep
      omega
    have split : ((states j).pendingDeposits electra).data.toList =
        ahead'.take preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ++
          (ahead'.drop preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ++ deposit :: behind') := by
      rw [queue, ← List.append_assoc, List.take_append_drop]
    have front : ((states j).pendingDeposits electra).data.toList.take
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat =
          ahead'.take preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
      rw [queue, List.take_append_of_le_length room]
    obtain ⟨-, -, moved, -⟩ := processPendingDeposits_postponedFront split
      (by rw [List.length_take]; omega)
      (fun d member => finalized j within d (front ▸ member))
      (fun d member => exited j within d (front ▸ member)) (computed j within)
    obtain ⟨added, grown⟩ := appended j within
    refine ⟨ahead'.drop preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat,
      behind' ++ ahead'.take preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ++ added, ?_, ?_⟩
    · rw [grown, moved]
      simp
    · rw [List.length_drop, length, Nat.succ_mul]
      generalize j * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = done
      omega

/-- **From PQ the postponement of a deposit to an XMSS key does not read its credentials.**

A deposit that names an XMSS key reaches the first validator with that key.

That does not read its credentials, amount or signature.

So whoever sends it, it is postponed while that validator exits and is not withdrawable. -/
theorem depositTargetStatus_xmss_credentials (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {nextEpoch : Epoch} {pubkey : BLSPubkey} (xmss : isLegacyPubkey pubkey.bytes = false)
    (one other : Bytes32) :
    depositTargetStatus state nextEpoch pubkey one =
      depositTargetStatus state nextEpoch pubkey other := by
  simp only [depositTargetStatus, depositTargetPosition, validatorDepositRecordPubkey, pq,
    ↓reduceIte, computeValidatorDepositPubkey, xmss, Bool.false_eq_true]

/-- **From PQ a request to an XMSS key with no preregistration joins the queue, from anyone.**

Whatever its credentials, amount and signature, its deposit joins the end of the queue.

The premise `unregistered` says that no preregistration has the key of the request. -/
theorem processDepositRequest_pq_xmss_appended (electra : .pectra ≤ fork) (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {request : DepositRequest}
    (xmss : isLegacyPubkey request.pubkey.bytes = false)
    (unregistered : (state.validatorPreregistrations pq).data.find? (·.pubkey ==
      computeValidatorDepositPubkey request.pubkey.bytes request.withdrawalCredentials) = none)
    (computed : processDepositRequest state electra request = .ok after) :
    (after.pendingDeposits electra).data.toList =
      (state.pendingDeposits electra).data.toList ++ [requestedDeposit state request] := by
  rcases processDepositRequest_pq_cases electra pq computed with
    ⟨-, bls | ⟨_, found, -⟩⟩ | ⟨-, queue, -⟩
  · exact absurd (xmss.symm.trans bls) (by decide)
  · rw [unregistered] at found
    cases found
  · exact queue

end EthLib.Consensus
