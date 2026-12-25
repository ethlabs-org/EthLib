module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
-- The proofs use the private frames of the queue of partial withdrawals.
import all EthLib.Consensus.Proofs.Transition.EffectiveFall
-- The proofs use the private step of one exit, and its cost at one position.
import all EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import EthLib.Consensus.Proofs.Transition.BlockAccepted.Room
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: the valid voluntary exits of a Gloas or Heze block succeed

The conditions on an exit are facts that a reader checks on the exit and on one state.

An exit changes only its own validator, so the exits of distinct validators succeed in order.

The steps of a block before its exits keep the conditions, with two exceptions.

A slashing or a request of the parent payload can start the exit of the validator.

Such a request can also queue a partial withdrawal, which bars the exit from [EIP-7251] on.

[EIP-7251]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7251.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A signed exit of a validator that is active for long enough and has not started to exit.

`ExitOpenAfterWithdrawals` holds the other condition, on the queue of partial withdrawals. -/
structure ValidVoluntaryExit (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (signed : SignedVoluntaryExit) : Prop where
  /-- The exit is not for a later epoch. -/
  notLater : signed.message.epoch ≤ getCurrentEpoch state
  /-- The validator is active, stays, has served its period, and signed the exit. -/
  validator : ∃ validator, getValidator state signed.message.validatorIndex = .ok validator ∧
    isActiveValidator validator (getCurrentEpoch state) = true ∧
    validator.exitEpoch = FAR_FUTURE_EPOCH ∧
    validator.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat ≤
      (getCurrentEpoch state).toNat ∧
    ∃ domain root, voluntaryExitDomain config state signed.message.epoch = .ok domain ∧
      computeSigningRoot signed.message domain = .ok root ∧
      checks.verify validator.pubkey (bytesOfVector root) signed.signature = true

/-- After the withdrawals of a block, a validator has no exit epoch, and no withdrawal waits for it.

A request of the parent payload may start its exit, or queue a partial withdrawal.

The withdrawals of the block may pay the last one, which then no longer bars the exit. -/
def ExitOpenAfterWithdrawals (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (block : BeaconBlock preset fork) (index : ValidatorIndex) : Prop :=
  ∀ parented headed withdrawn,
    processParentExecutionPayload config checks state gloas block.body = .ok parented →
    processBlockHeader parented block = .ok headed →
    processWithdrawals headed (Nat.le_trans (by decide) gloas)
      (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn →
    (∀ validator, getValidator withdrawn index = .ok validator →
      validator.exitEpoch = FAR_FUTURE_EPOCH) ∧
    getPendingBalanceToWithdraw withdrawn (Nat.le_trans (by decide) gloas) index = .ok 0

/-- **A valid voluntary exit succeeds** when its validator can start to exit. -/
theorem processVoluntaryExit_exists_ok_of_valid {signed : SignedVoluntaryExit}
    (valid : ValidVoluntaryExit config checks state signed)
    -- From Electra no partial withdrawal waits for the validator.
    (unqueued : ∀ electra : .pectra ≤ fork,
      getPendingBalanceToWithdraw state electra signed.message.validatorIndex = .ok 0)
    -- Starting the exit of the validator succeeds.
    (exits : ∃ after, initiateValidatorExit config state signed.message.validatorIndex =
      .ok after) :
    -- The voluntary exit succeeds.
    ∃ after, processVoluntaryExit config checks state signed = .ok after := by
  obtain ⟨after, exited⟩ := exits
  obtain ⟨validator, found, active, stays, served, domain, root, domainOk, rootOk, verified⟩ :=
    valid.validator
  have current := (getCurrentEpoch state).toNat_lt
  have eligible : addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD =
      .ok (validator.activationEpoch + config.SHARD_COMMITTEE_PERIOD) :=
    addChecked_of_lt (by omega)
  have longEnough : validator.activationEpoch + config.SHARD_COMMITTEE_PERIOD ≤
      getCurrentEpoch state := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact served
  have pending : checkNoPendingWithdrawal state signed.message.validatorIndex = .ok () := by
    have read : pendingBalanceToWithdraw state signed.message.validatorIndex = .ok 0 := by
      unfold pendingBalanceToWithdraw
      split
      · exact unqueued _
      · rfl
    simp only [checkNoPendingWithdrawal, read, liftAccessor, Except.mapError, bind, Except.bind,
      ensure, ↓reduceIte]
  refine ⟨after, ?_⟩
  unfold processVoluntaryExit
  simp only [found, active, stays, valid.notLater, eligible, longEnough, pending, domainOk,
    liftSsz_ok.mpr rootOk, verified, exited, liftAccessor, liftArith, Except.mapError, ensure,
    ↓reduceIte, bind, Except.bind]

/-- A valid exit stays valid while its validator keeps its key and activation, and stays. -/
private theorem ValidVoluntaryExit.of_kept {signed : SignedVoluntaryExit}
    -- The exit is valid on `state`.
    (valid : ValidVoluntaryExit config checks state signed)
    -- The slot stays.
    (slot : after.slot = state.slot)
    -- The fork versions stay.
    (versions : after.forkVersions = state.forkVersions)
    -- The genesis validators root stays.
    (root : after.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- If the validator has an activation epoch, it keeps its key and that epoch, and stays.
    (kept : ∀ old, getValidator state signed.message.validatorIndex = .ok old →
      old.activationEpoch ≠ FAR_FUTURE_EPOCH →
      ∃ later, getValidator after signed.message.validatorIndex = .ok later ∧
        later.pubkey = old.pubkey ∧ later.activationEpoch = old.activationEpoch ∧
        later.exitEpoch = FAR_FUTURE_EPOCH) : ValidVoluntaryExit config checks after signed := by
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  obtain ⟨old, found, active, stays, served, domain, signing, domainOk, rootOk, verified⟩ :=
    valid.validator
  have started := active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at started
  rw [stays] at started
  obtain ⟨later, read, key, activation, waits⟩ := kept old found (by
    intro far
    rw [far] at started
    exact UInt64.lt_irrefl _ (UInt64.lt_of_le_of_lt started.1 started.2))
  refine ⟨by rw [epoch]; exact valid.notLater, later, read, ?_, waits,
    by rw [epoch, activation]; exact served, domain, signing, ?_, rootOk,
    by rw [key]; exact verified⟩
  · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, epoch, activation, waits]
    exact started
  · rw [← domainOk]
    simp only [voluntaryExitDomain, getDomain, epoch, versions, root]

/-- **Valid voluntary exits of distinct validators succeed in order**, from Gloas.

A bound covers the first epoch of a new exit, the end of the exit queue and each set exit epoch.

The bound plus the cost still owed plus the withdrawal delay is below `2^64 - 1`. -/
theorem foldlM_processVoluntaryExit_exists_ok_of_valid {exits : List SignedVoluntaryExit}
    -- A bound on exit epochs, and the fork is Gloas or later.
    {bound : Nat} (gloas : .glamsterdam ≤ fork)
    -- The churn quotient of exits is not 0.
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    -- The increment is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    -- The increment is at most the least churn.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The registry is within its limit, and its effective balances sum below `2^64`.
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The first epoch of a new exit is at most the bound.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound)
    -- From Electra the end of the exit queue is at most the bound.
    (queue : ∀ electra : .pectra ≤ fork, (state.earliestExitEpoch electra).toNat ≤ bound)
    -- Each exit epoch set in the registry is at most the bound.
    (started : ExitsBelow state bound)
    -- The churn carried plus three times the exit churn ceiling is below `2^64`.
    (carried : ∀ electra : .pectra ≤ fork,
      (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state < 2 ^ 64)
    -- From PQ the exit churn reads the attesting set of the current epoch.
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state))
    -- The bound plus the cost still owed plus the withdrawal delay is below `2^64 - 1`.
    (room : bound + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    -- Each exit is valid, and no two name one validator.
    (valid : ∀ signed ∈ exits, ValidVoluntaryExit config checks state signed ∧
      ∀ electra : .pectra ≤ fork,
        getPendingBalanceToWithdraw state electra signed.message.validatorIndex = .ok 0)
    (apart : (exits.map (·.message.validatorIndex)).Nodup) :
    -- The exits succeed in order.
    ∃ after, exits.foldlM (processVoluntaryExit config checks) state = .ok after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  rw [exitCost_eq_exitCostAt] at room
  -- Each exit moves the bound by at most the cost that its validator stops owing.
  suffices walk : ∀ (exits : List SignedVoluntaryExit) (now : BeaconState preset fork)
      (bound : Nat), Kept config electra state now bound →
      (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound →
      bound + exitCostAt now (List.range state.validators.data.size) +
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1 →
      now.validators.data.size = state.validators.data.size →
      (∀ signed ∈ exits, ValidVoluntaryExit config checks now signed ∧
        ∀ electra : .pectra ≤ fork,
          getPendingBalanceToWithdraw now electra signed.message.validatorIndex = .ok 0) →
      (exits.map (·.message.validatorIndex)).Nodup →
      ∃ after, exits.foldlM (processVoluntaryExit config checks) now = .ok after from
    walk exits state bound ⟨rfl, rfl, rfl, queue electra, started, Nat.le_max_left _ _,
      fun _ _ => rfl⟩ first room rfl valid apart
  clear valid apart first queue started room exits bound
  intro exits
  induction exits with
  | nil => exact fun now _ _ _ _ _ _ _ => ⟨now, rfl⟩
  | cons signed rest ih =>
    intro now bound kept first room size valid apart
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp apart
    obtain ⟨here, unqueued⟩ := valid signed List.mem_cons_self
    obtain ⟨validator, found, -⟩ := here.validator
    have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
    have member : signed.message.validatorIndex.toNat ∈
        List.range state.validators.data.size := List.mem_range.mpr (size ▸ inside)
    have cost := exitCostAt_single_le (state := now) member
    rw [exitCostAt_single inside] at cost
    obtain ⟨middle, exited, later, grows, keptLater, moved, others⟩ :=
      initiateValidatorExit_kept (start := state) (by rw [ite_eq_left gloas]; exact quotient)
        within summed increment minimum (fun early => absurd gloas (Nat.not_le_of_lt early))
        first (carried electra) kept inRange held inside (by omega)
    obtain ⟨after, ok⟩ := processVoluntaryExit_exists_ok_of_valid here unqueued ⟨middle, exited⟩
    obtain rfl := Except.ok.inj (exited.symm.trans (processVoluntaryExit_initiates ok))
    have updated := exitCostAt_update others List.nodup_range member
    have frame := (frame_processVoluntaryExit ok).toFrame
    obtain ⟨last, restOk⟩ := ih middle later keptLater (first.trans grows) (by omega)
      ((sameSizes_processVoluntaryExit ok).1.trans size)
      (fun other listed => by
        have different : other.message.validatorIndex.toNat ≠
            signed.message.validatorIndex.toNat := fun same =>
          absent (List.mem_map.mpr ⟨other, listed, UInt64.toNat_inj.mp same⟩)
        obtain ⟨before, waiting⟩ := valid other (List.mem_cons_of_mem _ listed)
        refine ⟨before.of_kept frame.slot frame.forkVersions frame.genesisValidatorsRoot
          fun old read _ => ?_, fun electra => ?_⟩
        rotate_left
        · have same := partialsSame_initiateValidatorExit exited electra
          rw [getPendingBalanceToWithdraw_eq_ok_zero_iff, same,
            ← getPendingBalanceToWithdraw_eq_ok_zero_iff]
          exact waiting electra
        · obtain ⟨owner, ownerRead, -, stays, -⟩ := before.validator
          obtain rfl := Except.ok.inj (ownerRead.symm.trans read)
          refine ⟨owner, ?_, rfl, rfl, stays⟩
          rw [getValidator_eq_ok_iff] at read ⊢
          rw [others _ different]
          exact read) distinct
    exact ⟨last, by rw [List.foldlM_cons, ok]; exact restOk⟩

/-! ## The steps of a block before its exits -/

/-- A step that keeps one validator, and adds nothing to the queue of partial withdrawals. -/
private def Untouched (index : ValidatorIndex) (state after : BeaconState preset fork) : Prop :=
  after.validators.data[index.toNat]? = state.validators.data[index.toNat]? ∧
    ∀ electra : .pectra ≤ fork, (after.pendingPartialWithdrawals electra).data.toList.Sublist
      (state.pendingPartialWithdrawals electra).data.toList

private theorem Untouched.refl (index : ValidatorIndex) (state : BeaconState preset fork) :
    Untouched index state state := ⟨rfl, fun _ => List.Sublist.refl _⟩

private theorem Untouched.trans {index : ValidatorIndex}
    {first second third : BeaconState preset fork} (one : Untouched index first second)
    (two : Untouched index second third) : Untouched index first third :=
  ⟨two.1.trans one.1, fun electra => (two.2 electra).trans (one.2 electra)⟩

/-- A step that keeps the queue of partial withdrawals and one validator. -/
private theorem Untouched.of_same {index : ValidatorIndex}
    (validator : after.validators.data[index.toNat]? = state.validators.data[index.toNat]?)
    (same : PartialsSame state after) : Untouched index state after :=
  ⟨validator, fun electra => by rw [same electra]⟩

/-- The slashing of another validator leaves this one, and the queue. -/
private theorem untouched_slashValidator {index slashed : ValidatorIndex}
    (other : slashed ≠ index)
    (ok : slashValidator config state slashed = .ok after) : Untouched index state after :=
  .of_same ((slashValidator_others ok).2 _ fun same => other (UInt64.toNat_inj.mp same.symm))
    (slashValidator_partialsSame ok)

/-- **A voluntary exit that is valid before a block is valid where the exits of the block start.**

The conditions on the validator are those that the earlier steps of the block can break. -/
theorem ValidVoluntaryExit.attested {signed : SignedVoluntaryExit}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input proposed first attested : BeaconState preset fork} {parentSlot : Slot}
    -- The exit is valid on the state before the block.
    (valid : ValidVoluntaryExit config checks state signed)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- After the withdrawals its validator has not started to exit, and no withdrawal waits.
    (opened : ExitOpenAfterWithdrawals config checks state gloas block
      signed.message.validatorIndex)
    -- No slashing of the block names the validator.
    (unslashed : signed.message.validatorIndex ∉
      block.body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex) ++
        block.body.attesterSlashings.data.toList.flatMap slashingIndices)
    -- The steps before the exits succeed.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings take `input` to `proposed`.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- The attester slashings take `proposed` to `first`.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    -- The attestations take `first` to `attested`.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) first = .ok attested) :
    -- The exit is valid on `attested`, and from Electra no partial withdrawal waits for it.
    ValidVoluntaryExit config checks attested signed ∧ ∀ electra : .pectra ≤ fork,
      getPendingBalanceToWithdraw attested electra signed.message.validatorIndex = .ok 0 := by
  -- From the state before the block, the validator keeps its key and its activation.
  have frame := (frame_operationsInput started).toFrame.trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      proposedOk).toFrame.trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok)
      slashedOk).toFrame.trans <|
    Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) attestedOk
  have life : RegistryLifecycle state attested :=
    (started.step_of RegistryLifecycle RegistryLifecycle.refl RegistryLifecycle.trans
      (fun _ ok => registryLifecycle_processParentExecutionPayload_atFork ok)
      registryLifecycle_processBlockHeader
      (fun _ ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok)))
      registryLifecycle_processRandao
      (fun _ ok => registryLifecycle_processEth1Data ok)).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processProposerSlashing ok)
      proposedOk).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processAttesterSlashing ok)
      slashedOk).trans <|
    RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processAttestation ok) attestedOk
  -- After the withdrawals, no step before the exits touches the validator or adds to the queue.
  obtain ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk,
    eth1Ok⟩ := started
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  rw [dite_eq_left gloas] at paidOk
  rw [dite_eq_left bellatrix, processBlockExecution, dite_eq_left gloas] at executionOk
  obtain ⟨withdrawn, withdrawnOk, bidOk⟩ := bind_ok_iff.mp executionOk
  obtain ⟨stays, unqueued⟩ := opened parented headed withdrawn paidOk headerOk withdrawnOk
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, not_or, not_exists, not_and]
    at unslashed
  have bid : Untouched signed.message.validatorIndex withdrawn executed := by
    obtain ⟨_, rfl⟩ := processExecutionPayloadBid_eq bidOk
    exact .refl _ _
  have randao : Untouched signed.message.validatorIndex executed revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq randaoOk
    exact .refl _ _
  have eth1 : Untouched signed.message.validatorIndex revealed input := by
    split at eth1Ok
    · obtain ⟨-, -, rest⟩ := processEth1Data_eq eth1Ok
      rw [← rest]
      exact ⟨rfl, fun _ => List.Sublist.refl _⟩
    · cases eth1Ok
      exact .refl _ _
  have proposers : Untouched signed.message.validatorIndex input proposed :=
    foldlM_ok_invariant_of_mem (Untouched signed.message.validatorIndex input)
      (fun _ slashing _ member before ok => before.trans
        (untouched_slashValidator (unslashed.1 slashing member)
          (slashValidator_of_processProposerSlashing ok))) (.refl _ _) proposedOk
  have attesters : Untouched signed.message.validatorIndex proposed first :=
    foldlM_ok_invariant_of_mem (Untouched signed.message.validatorIndex proposed)
      (fun middle slashing _ member before ok => before.trans <|
        foldlM_ok_invariant_of_mem
          (fun step : BeaconState preset fork × Bool =>
            Untouched signed.message.validatorIndex middle step.1)
          (fun step index next listed held one => by
            obtain ⟨now, flag⟩ := step
            obtain ⟨run, rfl⟩ := slashIfSlashable_steps one
            exact held.trans (run.result_of flag (.refl _ _) fun _ _ slashed =>
              untouched_slashValidator (fun same => unslashed.2 slashing member (same ▸ listed))
                slashed))
          (show Untouched signed.message.validatorIndex middle (middle, false).1 from .refl _ _)
          (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) (.refl _ _) slashedOk
  have votes : Untouched signed.message.validatorIndex first attested :=
    foldlM_ok_rel (Untouched signed.message.validatorIndex) (.refl _) .trans
      (fun _ _ _ ok => .of_same (by rw [(processAttestation_registry ok).1])
        (.of_frame fun electra => attestation_departureQueues electra ok)) attestedOk
  have untouched := bid.trans <| randao.trans <| eth1.trans <|
    proposers.trans <| attesters.trans votes
  refine ⟨valid.of_kept frame.slot frame.forkVersions frame.genesisValidatorsRoot
    fun old found assigned => ?_, fun electra => ?_⟩
  rotate_left
  · have none := getPendingBalanceToWithdraw_eq_ok_zero_iff.mp unqueued
    exact getPendingBalanceToWithdraw_eq_ok_zero_iff.mpr fun withdrawal member =>
      none withdrawal ((untouched.2 electra).subset member)
  · have read := getValidator_eq_ok_iff.mp found
    obtain ⟨later, laterRead, step⟩ := life.validators _ old read
    obtain ⟨same, sameRead, key⟩ :=
      validators_getElem?_of_validatorKeys_prefix frame.pubkeysPrefix read
    obtain rfl := Option.some.inj (laterRead.symm.trans sameRead)
    refine ⟨later, getValidator_eq_ok_iff.mpr laterRead, key, step.activationEpoch assigned,
      stays later (getValidator_eq_ok_iff.mpr (untouched.1.symm.trans laterRead))⟩

end EthLib.Consensus
