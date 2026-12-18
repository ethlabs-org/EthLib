module

public import EthLib.Consensus.Proofs.Transition.DepositLedger
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.Transition.RegistryKept

/-!
# Proofs: the refund record of a legacy deposit is never active, and pays out only to execution
credentials

From PQ a deposit that names a BLS key and finds no validator with its bound key creates one.

That validator exits at the current epoch (`apply_pending_deposit`, pq/beacon-chain.md:1963–1997).

It is withdrawable `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` epochs later (pq-orbit b4a00e5ab).

It is never active at any epoch, so it is never an attesting candidate.

The sweep pays it only if its credentials are execution ones (0x01 or 0x02).

Credentials with another prefix, 0x03 to 0xff, are credited but never paid.

Nothing from PQ can change them, and such validators have been locked since Electra.

A later deposit to the same key and credentials is postponed while it is not withdrawable.

Once it is withdrawable, that deposit is credited outside the churn.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## A validator that exits by the epoch it is created in -/

/-- **A position absent at a state, whose later validator exits by a bound, is never active.**

Activity is kept up to the bound from the state on, where the position holds no validator.

From the exit epoch on, no validator is active. -/
theorem isActiveAt_eq_false_of_lateExit {fork post : Base.Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} {bound : Epoch} (kept : ActiveKept bound s t) {i : Nat}
    (absent : s.validators.data.size ≤ i) {v : Validator} (found : t.validators.data[i]? = some v)
    (reached : v.exitEpoch ≤ bound) (epoch : Epoch) :
    isActiveAt t epoch i = false := by
  by_cases before : epoch < v.exitEpoch
  · rw [kept epoch (UInt64.le_trans (UInt64.le_of_lt before) reached) i]
    simp [isActiveAt, Array.getElem?_eq_none absent]
  · simp [isActiveAt, found, isActiveValidator, before]

/-- A position that is not active at an epoch is not an attesting candidate of it. -/
theorem not_mem_getAttestingCandidates {fork : Base.Fork} {t : BeaconState preset fork}
    {epoch : Epoch} {i : Nat} (inactive : isActiveAt t epoch i = false)
    {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates t epoch = .ok candidates) :
    ∀ index ∈ candidates, index.toNat ≠ i := by
  intro index member same
  obtain ⟨validator, read, active, -⟩ := (getAttestingCandidates_spec computed).2 index member
  rw [same] at read
  rw [isActiveAt_eq_true_iff.mpr ⟨validator, read, active⟩] at inactive
  cases inactive

/-- A slot never moves the current epoch back. -/
private theorem AdvanceSlotRun.epoch_le {fork : Base.Fork} {s : BeaconState preset fork}
    (slotRun : AdvanceSlotRun config checks s) :
    getCurrentEpoch s ≤ getCurrentEpoch slotRun.result := by
  have value := (addChecked_ok_iff.mp slotRun.nextOk).2
  rw [UInt64.le_iff_toNat_le]
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at value ⊢
  rw [value]
  exact Nat.div_le_div_right (Nat.le_succ _)

/-- A state from which a slot succeeds has a current epoch below `FAR_FUTURE_EPOCH`. -/
private theorem AdvanceSlotRun.epoch_ne_far {fork : Base.Fork} {s : BeaconState preset fork}
    (slotRun : AdvanceSlotRun config checks s) : getCurrentEpoch s ≠ FAR_FUTURE_EPOCH := by
  intro far
  have fits := (addChecked_ok_iff.mp slotRun.nextOk).1
  have epoch := congrArg UInt64.toNat far
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at epoch fits
  have below := Nat.div_le_self s.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  change _ = 2 ^ 64 - 1 at epoch
  simp only [UInt64.toNat_one] at fits
  omega

/-- The registry and the slot of a state, kept by a step: assigned epochs stay, sizes grow. -/
private def SlotLifecycle {fork : Base.Fork} (a b : BeaconState preset fork) : Prop :=
  RegistryLifecycle a b ∧ b.slot = a.slot

private theorem SlotLifecycle.trans {fork : Base.Fork} {a b c : BeaconState preset fork}
    (one : SlotLifecycle a b) (two : SlotLifecycle b c) : SlotLifecycle a c :=
  ⟨one.1.trans two.1, two.2.trans one.2⟩

private theorem slotLifecycle_applyPendingDeposits {fork : Base.Fork}
    {deposits : List PendingDeposit} {a b : BeaconState preset fork}
    (computed : deposits.foldlM (applyPendingDeposit config checks) a = .ok b) :
    SlotLifecycle a b :=
  foldlM_ok_invariant (SlotLifecycle a)
    (fun _ _ _ before ok => before.trans
      ⟨registryLifecycle_applyPendingDeposit ok, (applyPendingDeposit_forkActiveAt ok).1⟩)
    ⟨.refl a, rfl⟩ computed

private theorem slotLifecycle_epochTrace {fork : Base.Fork} {stages : List EpochStage}
    {a b : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages a b) : SlotLifecycle a b :=
  trace.transport SlotLifecycle (fun a => ⟨.refl a, rfl⟩) (fun one two => one.trans two)
    (fun _ _ _ _ ok => ⟨(EpochStage.action_cases.mp ok).registryLifecycle_atFork,
      (EpochStage.action_cases.mp ok).slot_eq⟩)

/-- A step that keeps every existing validator at its index keeps the registry facts. -/
private theorem RegistryKept.of_getElem? {fork post : Base.Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post}
    (kept : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      t.validators.data[i]? = some v) :
    RegistryKept s t where
  life := by
    refine ⟨?_, fun i v found => ⟨v, kept i v found, .refl v⟩⟩
    rcases Nat.eq_zero_or_pos s.validators.data.size with empty | nonempty
    · omega
    have last := kept _ _ (Array.getElem?_eq_getElem (Nat.sub_lt nonempty Nat.one_pos))
    have := (Array.getElem?_eq_some_iff.mp last).1
    omega
  slashed i v found flag := ⟨v, kept i v found, flag⟩
  withdrawable i v w found read _ := by
    rw [kept i v found, Option.some.injEq] at read
    subst read
    exact ⟨UInt64.le_refl _, .inr rfl⟩

/-- Pending deposits applied in turn keep the registry facts. -/
private theorem registryKept_applyPendingDeposits {fork : Base.Fork}
    {deposits : List PendingDeposit} {a b : BeaconState preset fork}
    (computed : deposits.foldlM (applyPendingDeposit config checks) a = .ok b) :
    RegistryKept a b :=
  foldlM_ok_invariant (RegistryKept a)
    (fun _ _ _ before ok => before.trans
      (RegistryKept.of_getElem? fun _ _ found => applyPendingDeposit_getElem? ok found))
    (RegistryKept.of_data rfl) computed

/-! ## The refund record -/

/-- **The refund record of a legacy deposit is never active, and never an attesting candidate.**

Take a slot from the PQ state `s` whose epoch step reaches the pending deposits at `input`.

The pass of that step applies the deposits `before`, reaching `u`, then the deposit `d`.

`d` names a BLS key, has credentials other than BLS ones, and no validator holds its bound key.

It adds a validator at position `u.validators.data.size`: the refund record.

The record holds the bound key and the credentials of `d`, and has no activation epoch.

It exits at the current epoch `e` and is withdrawable at `e + MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

At every state that a run reaches from the end of the slot, it keeps the exit epoch `e`.

There its withdrawable epoch is still the one written at creation, unless it is slashed.

There it is active at no epoch, and it is in no list of attesting candidates.

`processPendingDeposits_applied` gives the run of the pass, and `processEpoch_cut` the stages. -/
theorem legacyRefund_neverActive {s : BeaconState preset .pq}
    (slotRun : AdvanceSlotRun config checks s) {input : BeaconState preset .pq}
    (head : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .pendingDeposits) slotRun.cached input)
    (run : PendingDepositsRun config checks input (by decide))
    (tail : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesAfter .pendingDeposits) run.result slotRun.epoched)
    {before later : List PendingDeposit} {d : PendingDeposit}
    (split : run.applied = before ++ d :: later) {u u' : BeaconState preset .pq}
    (reached : before.foldlM (applyPendingDeposit config checks) input = .ok u)
    (created : applyPendingDeposit config checks u d = .ok u')
    (legacy : isLegacyPubkey d.pubkey.bytes = true)
    (credentials : d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    (new : depositTargetPosition u d.pubkey d.withdrawalCredentials = none)
    {y : ForkedBeaconState preset} (afterwards : Run config checks ⟨.pq, slotRun.result⟩ y) :
    ∃ refund : Validator,
      u'.validators.data[u.validators.data.size]? = some refund ∧
      refund.pubkey = validatorDepositRecordPubkey .pq d.pubkey d.withdrawalCredentials ∧
      refund.withdrawalCredentials = d.withdrawalCredentials ∧
      refund.activationEpoch = FAR_FUTURE_EPOCH ∧
      refund.exitEpoch = getCurrentEpoch s ∧
      refund.withdrawableEpoch.toNat =
        (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      (∃ later, y.state.validators.data[u.validators.data.size]? = some later ∧
        later.exitEpoch = refund.exitEpoch ∧
        (later.slashed = true ∨ later.withdrawableEpoch = refund.withdrawableEpoch)) ∧
      ∀ epoch, isActiveAt y.state epoch u.validators.data.size = false ∧
        ∀ candidates, getAttestingCandidates y.state epoch = .ok candidates →
          ∀ index ∈ candidates, index.toNat ≠ u.validators.data.size := by
  -- From the start of the slot to `u`, the registry only grows, and the slot stays.
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have toCached : SlotLifecycle s slotRun.cached :=
    ⟨.of_data (by rw [cachedEq]), by rw [cachedEq]⟩
  have toU : SlotLifecycle s u :=
    toCached.trans ((slotLifecycle_epochTrace head).trans
      (slotLifecycle_applyPendingDeposits reached))
  have epochU : getCurrentEpoch u = getCurrentEpoch s := by
    simp only [getCurrentEpoch, toU.2]
  -- The deposit adds the refund record at the end of the registry.
  obtain ⟨added, addedOk, ⟨notLegacy, -⟩ |
      ⟨-, index, validator, withdrawable, position, read, delay, written⟩⟩ :=
    applyPendingDeposit_new_pq (by decide) new credentials created
  · rw [legacy] at notLegacy
    cases notLegacy
  obtain ⟨pushed, -⟩ := exitAtOnce_spec addedOk position read written
  have epochAdded : getCurrentEpoch added = getCurrentEpoch u := by
    simp only [getCurrentEpoch, addValidatorToRegistry_slot addedOk]
  set refund : Validator := { getValidatorFromDeposit preset .pq
      (validatorDepositRecordPubkey .pq d.pubkey d.withdrawalCredentials) d.withdrawalCredentials
      d.amount (depositRecordKeys .pq d).1 (depositRecordKeys .pq d).2 with
    exitEpoch := getCurrentEpoch added, withdrawableEpoch := withdrawable } with refundEq
  have foundU' : u'.validators.data[u.validators.data.size]? = some refund := by
    rw [pushed, Array.getElem?_push_size]
  have exitEq : refund.exitEpoch = getCurrentEpoch s := epochAdded.trans epochU
  have set : refund.exitEpoch ≠ FAR_FUTURE_EPOCH := exitEq ▸ slotRun.epoch_ne_far
  -- From `u'` to the end of the run, the record keeps its exit epoch and its withdrawable epoch.
  have rest : (d :: later).foldlM (applyPendingDeposit config checks) u = .ok run.next := by
    have applies := run.applies
    rw [split, List.foldlM_append, reached] at applies
    exact applies
  rw [List.foldlM_cons, created] at rest
  have toEpoched : RegistryKept run.result slotRun.epoched :=
    tail.transport (fun a b => RegistryKept a b) (fun _ => RegistryKept.of_data rfl)
      (fun one two => one.trans two)
      (fun _ _ _ _ computed => (EpochStage.action_cases.mp computed).registryKept)
  have toEnd : RegistryKept u' y.state :=
    (registryKept_applyPendingDeposits rest).trans
      ((RegistryKept.of_data (s := run.next) (t := run.result) rfl).trans
      (toEpoched.trans ((RegistryKept.of_data (s := slotRun.epoched) (t := slotRun.result)
        rfl).trans (afterwards.registryKept_of_sides (.inr (by dsimp only; decide))))))
  obtain ⟨final, foundY, life⟩ := toEnd.life.validators _ _ foundU'
  have finalExit : final.exitEpoch = refund.exitEpoch := life.exitEpoch set
  have finalWithdrawable := (toEnd.withdrawable _ _ _ foundU' foundY set).2
  -- Activity up to the current epoch of `s` is kept, where the position held no validator.
  have keptSlot : ActiveKept (getCurrentEpoch s) s slotRun.result :=
    (activeKept_advanceSlot (advanceSlot_eq_result slotRun)).mono
      (getCurrentEpoch_le_activityFixedEpoch s)
  have keptRun : ActiveKept (getCurrentEpoch s) slotRun.result y.state :=
    (activeKept_of_chainSteps_of_pq afterwards.chainSteps (by dsimp only; decide)).mono
      (UInt64.le_trans slotRun.epoch_le (getCurrentEpoch_le_activityFixedEpoch _))
  have kept := keptSlot.trans keptRun
  have inactive : ∀ epoch, isActiveAt y.state epoch u.validators.data.size = false :=
    isActiveAt_eq_false_of_lateExit kept toU.1.size_le foundY
      (by rw [finalExit, exitEq]; exact UInt64.le_refl _)
  refine ⟨refund, foundU', rfl, rfl, rfl, exitEq, ?_, ⟨final, foundY, finalExit,
    finalWithdrawable⟩,
    fun epoch => ⟨inactive epoch, fun _ computed =>
      not_mem_getAttestingCandidates (inactive epoch) computed⟩⟩
  show withdrawable.toNat = _
  rw [(addChecked_ok_iff.mp delay).2, epochAdded, epochU]

/-! ## Payout and later deposits -/

/-- **Control: credentials other than execution ones are credited but never paid.**

The sweep pays a whole balance only to a validator with execution credentials, 0x01 or 0x02.

So a refund record with credentials 0x03 to 0xff is never fully withdrawable, at any epoch.

This is eligibility for a full withdrawal at a fixed record, not an executed sweep. -/
theorem isFullyWithdrawableValidator_of_not_execution {validator : Validator} {balance : Gwei}
    (notExecution : hasExecutionWithdrawalCredential validator = false) (epoch : Epoch) :
    isFullyWithdrawableValidator .pq validator balance epoch = false := by
  have electra : Fork.pectra ≤ Fork.pq := by decide
  simp [isFullyWithdrawableValidator, hasWithdrawalAddress, electra, notExecution]

/-- **A refund record with execution credentials is fully withdrawable after the delay.**

The premise `execution` is that its credentials are execution ones, 0x01 or 0x02.

From its withdrawable epoch on, a positive balance is fully withdrawable.

This is eligibility for a full withdrawal at a fixed record, not an executed sweep. -/
theorem isFullyWithdrawableValidator_of_execution {validator : Validator} {balance : Gwei}
    {epoch : Epoch} (execution : hasExecutionWithdrawalCredential validator = true)
    (due : validator.withdrawableEpoch ≤ epoch) (positive : 0 < balance) :
    isFullyWithdrawableValidator .pq validator balance epoch = true := by
  have electra : Fork.pectra ≤ Fork.pq := by decide
  simp [isFullyWithdrawableValidator, hasWithdrawalAddress, electra, execution, due, positive]

/-- **A later deposit to an exited validator waits until it is withdrawable, then is credited.**

Take a deposit that reaches the validator at position `i`, which exits at `e`.

Let `w = e + MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

The premise `unmoved` is that the withdrawable epoch of that validator is still `w`.

For the refund record on a run, `legacyRefund_followOn` proves it from the record not being slashed.

At a pass whose current epoch is below `w` the deposit has the status of a postponed one.

Then it moves to the end of the queue.

From epoch `w` on it is withdrawn: the pass applies it outside the churn, and it tops up that one.
-/
theorem refund_followOn_status {fork : Base.Fork} {t : BeaconState preset fork}
    {follow : PendingDeposit} {i : Nat} {holder : Validator}
    (reaches : depositTargetPosition t follow.pubkey follow.withdrawalCredentials = some i)
    (found : t.validators.data[i]? = some holder) (set : holder.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (unmoved : holder.withdrawableEpoch.toNat =
      holder.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {nextEpoch : Epoch} (next : nextEpoch.toNat = (getCurrentEpoch t).toNat + 1)
    {status : Bool × Bool}
    (read : depositTargetStatus t nextEpoch follow.pubkey follow.withdrawalCredentials =
      .ok status) :
    status = (true, decide (holder.exitEpoch.toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ (getCurrentEpoch t).toNat)) ∧
      ∀ after, applyPendingDeposit config checks t follow = .ok after →
        PqDepositCredited t follow after := by
  refine ⟨?_, fun _ applied => ?_⟩
  swap
  · obtain ⟨index, converted, raised⟩ := applyPendingDeposit_known_increase reaches applied
    exact .topUp i index reaches converted raised
  rw [depositTargetStatus_of_ok read]
  have first : t.validators.data.find? (·.pubkey ==
      validatorDepositRecordPubkey fork follow.pubkey follow.withdrawalCredentials) =
        some holder := by
    unfold depositTargetPosition at reaches
    rw [Array.find?_eq_bind_findIdx?_getElem?, reaches]
    exact found
  rw [first]
  have bound := holder.exitEpoch.toNat_lt
  have far : holder.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
    set (UInt64.toNat_inj.mp (same.trans rfl))
  simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_decide, unmoved, next]
  omega

/-- **A later deposit to the refund record waits until it is withdrawable, then tops it up.**

Take the refund record of `legacyRefund_neverActive`, at a state that a run reaches after its slot.

Let `e` be the current epoch of `s`, at which the record exits.

The premise `notSlashed` is that the record is not slashed at that state.

Let `w = e + MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

There a deposit that reaches the record is postponed while the current epoch is below `w`.

From epoch `w` on it is withdrawn: the pass applies it outside the churn, and it tops up the record.
-/
theorem legacyRefund_followOn {s : BeaconState preset .pq}
    (slotRun : AdvanceSlotRun config checks s) {input : BeaconState preset .pq}
    (head : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .pendingDeposits) slotRun.cached input)
    (run : PendingDepositsRun config checks input (by decide))
    (tail : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesAfter .pendingDeposits) run.result slotRun.epoched)
    {before later : List PendingDeposit} {d : PendingDeposit}
    (split : run.applied = before ++ d :: later) {u u' : BeaconState preset .pq}
    (reached : before.foldlM (applyPendingDeposit config checks) input = .ok u)
    (created : applyPendingDeposit config checks u d = .ok u')
    (legacy : isLegacyPubkey d.pubkey.bytes = true)
    (credentials : d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    (new : depositTargetPosition u d.pubkey d.withdrawalCredentials = none)
    {y : ForkedBeaconState preset} (afterwards : Run config checks ⟨.pq, slotRun.result⟩ y)
    {follow : PendingDeposit}
    (reaches : depositTargetPosition y.state follow.pubkey follow.withdrawalCredentials =
      some u.validators.data.size)
    (notSlashed : ∀ record, y.state.validators.data[u.validators.data.size]? = some record →
      record.slashed = false)
    {nextEpoch : Epoch} (next : nextEpoch.toNat = (getCurrentEpoch y.state).toNat + 1)
    {status : Bool × Bool}
    (read : depositTargetStatus y.state nextEpoch follow.pubkey follow.withdrawalCredentials =
      .ok status) :
    status = (true, decide ((getCurrentEpoch s).toNat +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ (getCurrentEpoch y.state).toNat)) ∧
      ∀ after, applyPendingDeposit config checks y.state follow = .ok after →
        PqDepositCredited y.state follow after := by
  obtain ⟨refund, -, -, -, -, exitEq, withdrawableEq, ⟨final, foundY, finalExit, moved⟩, -⟩ :=
    legacyRefund_neverActive slotRun head run tail split reached created legacy credentials new
      afterwards
  have same : final.withdrawableEpoch = refund.withdrawableEpoch := by
    rcases moved with flag | same
    · rw [notSlashed final foundY] at flag
      cases flag
    · exact same
  have exitS : final.exitEpoch = getCurrentEpoch s := finalExit.trans exitEq
  have result := refund_followOn_status (checks := checks) reaches foundY
    (exitS ▸ slotRun.epoch_ne_far)
    (by rw [same, withdrawableEq, exitS]) next read
  rw [exitS] at result
  exact result

end EthLib.Consensus
