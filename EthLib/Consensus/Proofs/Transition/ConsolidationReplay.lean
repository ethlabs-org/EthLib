module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.ActiveTotal
import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
import EthLib.Consensus.Proofs.Transition.SlashingAssessment

/-!
# Proofs: a consolidation request read twice

The consolidation requests of a block come from the request contract of EIP-7251.

That contract takes the same request twice, so one block can hold two copies of it.

From Electra, a copy right after the first leaves the state as the first copy left it.

A switch to compounding credentials leaves credentials that fail the switch check.

A queued consolidation gives its source an exit epoch, which fails the checks of a request.

Izar has no switch, and adds a cap on the consolidated balance.

A copy that finds the queue full returns before that cap.

A copy that reaches the cap reads the same balances and the same cap, so it passes again.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork}

/-- The first position with a key depends only on the keys of the registry. -/
theorem findValidatorByPubkey_map_val_of_validatorKeys {post : Base.Fork}
    {other : BeaconState preset post}
    -- The two registries hold the same keys, in the same order.
    (keys : validatorKeys other = validatorKeys state)
    (key : Cryptography.Bls.BLSPubkey) :
    -- The search for the key stops at the same position in both.
    (findValidatorByPubkey other key).map (·.val) =
      (findValidatorByPubkey state key).map (·.val) := by
  -- Both searches are a search for the key in the list of keys.
  have search : ∀ {f : Base.Fork} (s : BeaconState preset f),
      (findValidatorByPubkey s key).map (·.val) = (validatorKeys s).findIdx? (· == key) := by
    intro f s
    rw [findValidatorByPubkey, ← Array.findIdx?_eq_map_findFinIdx?_val, validatorKeys,
      List.findIdx?_map]
    cases s.validators.data
    simp [Function.comp_def]
  rw [search, search, keys]

/-- The validator that a search for a key finds has that key. -/
private theorem key_of_findValidatorByPubkey {key : Cryptography.Bls.BLSPubkey} {index : Nat}
    {validator : Validator}
    (first : (findValidatorByPubkey state key).map (·.val) = some index)
    (found : state.validators.data[index]? = some validator) : validator.pubkey = key := by
  obtain ⟨position, located, rfl⟩ := Option.map_eq_some_iff.mp first
  have keyed := (Array.findFinIdx?_eq_some_iff.mp located).1
  simp only [Array.getElem?_eq_getElem position.isLt, Option.some.injEq] at found
  subst found
  simpa using keyed

/-- From Electra, queueing a consolidation keeps the consolidation churn limit that was read before.

From PQ that read shows that the attesting set of the epoch names only validators. -/
private theorem getConsolidationChurnLimit_of_queueConsolidation {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    {limit : Gwei}
    -- The request takes `state` to `after`.
    (computed : processConsolidationRequest config state electra request = .ok after)
    -- It does so by queueing its source.
    (queued : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    -- The churn limit before the request is `limit`.
    (read : getConsolidationChurnLimit config state = .ok limit) :
    -- The churn limit after it is `limit` too.
    getConsolidationChurnLimit config after = .ok limit := by
  have step := activeStep_processConsolidationRequest computed
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, step.1]
  have effective := effectiveKept_consolidationRequest computed
  have total : getTotalActiveBalance after = getTotalActiveBalance state := by
    by_cases pq : .pq ≤ fork
    · -- The queueing writes neither the attesting sets nor an effective balance.
      have sets : SetsKept state after := by
        obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
        have one : SetsKept state run.churn.result.1 := .of_eq
        have two : SetsKept run.churn.result.1 run.written := setsKept_setValidator run.writtenOk
        exact one.trans (two.trans .of_eq)
      have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
      simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, bind_ok_iff] at read
      obtain ⟨_, totalOk, -⟩ := read
      obtain ⟨attestingSet, setOk, inside, -⟩ := (getTotalActiveBalance_ok_iff_of_pq pq).mp totalOk
      have members : ∀ held, getAttestingSet state pq (getCurrentEpoch state) = .ok held →
          ∀ i ∈ held.members, i.toNat < state.validators.data.size := fun held heldOk => by
        rw [setOk] at heldOk
        cases heldOk
        exact inside
      exact getTotalActiveBalance_eq_of_attesting pq step.1 (sets.getAttestingSet_eq pq _) members
        (sameSizes_processConsolidationRequest computed).1.ge
        fun held heldOk i member => effective _ (members held heldOk i member)
    · have before := Nat.lt_of_not_le pq
      exact DirectSafety.total_active_congr
        (step.2.mono (getCurrentEpoch_le_activityFixedEpoch state)) epoch effective before before
  rw [← read]
  simp only [getConsolidationChurnLimit, getActivationExitChurnLimit, getBalanceChurnLimit, total]

/-- From Electra, a consolidation request on the state that it returned keeps that state.

So a copy that directly follows the request changes nothing, when the delay is positive. -/
theorem processConsolidationRequest_replay_noop {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    -- The withdrawability delay is positive, so a queued source exits before `FAR_FUTURE_EPOCH`.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The request takes `state` to `after`.
    (computed : processConsolidationRequest config state electra request = .ok after) :
    -- The same request at `after` returns `after`.
    processConsolidationRequest config after electra request = .ok after := by
  -- The request keeps the keys, so the second copy finds the validators that the first found.
  have keys : validatorKeys after = validatorKeys state :=
    validatorKeys_eq_of_prefix_size (frame_processConsolidationRequest computed).pubkeysPrefix
      (sameSizes_processConsolidationRequest computed).1
  have find := findValidatorByPubkey_map_val_of_validatorKeys keys
  rcases consolidationRequest_cases computed with rfl | ⟨index, validator, accepted, switched⟩ |
    ⟨sourceIndex, source, targetIndex, target, accepted, queued⟩
  · exact computed
  · -- The switched validator has compounding credentials, which fail the switch check.
    obtain ⟨-, record, recordOk, compounding⟩ :=
      switchToCompoundingValidator_compounding switched
    obtain ⟨position, found, value⟩ :=
      Option.map_eq_some_iff.mp ((find request.sourcePubkey).trans accepted.first)
    have checked : ofNatChecked position.val = .ok index :=
      ofNatChecked_ok_iff.mpr ⟨value ▸ index.toNat_lt, value.symm⟩
    have recordIs : after.validators.data[position] = record := by
      have read := getValidator_eq_ok_iff.mp recordOk
      rw [← value] at read
      simpa using read
    have notEth1 : hasEth1WithdrawalCredential record = false := by
      simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
        beq_iff_eq] at compounding
      simp [hasEth1WithdrawalCredential, compounding, COMPOUNDING_WITHDRAWAL_PREFIX,
        ETH1_ADDRESS_WITHDRAWAL_PREFIX]
    rw [accepted.same] at found
    simp [processConsolidationRequest, accepted.same, found, checked, recordIs,
      isValidSwitchToCompoundingRequest, notEth1, bind, Except.bind, liftAccessor, liftArith,
      Except.mapError, pure, Except.pure]
  · -- The queued source has an exit epoch, which fails the check of the exit epochs.
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have notFar : run.churn.epoch ≠ FAR_FUTURE_EPOCH := by
      have added := (addChecked_ok_iff.mp run.withdrawalOk).1
      intro far
      rw [far] at added
      simp only [FAR_FUTURE_EPOCH, UInt64.toNat_ofNat'] at added
      omega
    obtain ⟨sourcePosition, sourceFound, sourceValue⟩ :=
      Option.map_eq_some_iff.mp ((find request.sourcePubkey).trans accepted.sourceFirst)
    obtain ⟨targetPosition, targetFound, targetValue⟩ :=
      Option.map_eq_some_iff.mp ((find request.targetPubkey).trans accepted.targetFirst)
    have sourceChecked : ofNatChecked sourcePosition.val = .ok sourceIndex :=
      ofNatChecked_ok_iff.mpr ⟨sourceValue ▸ sourceIndex.toNat_lt, sourceValue.symm⟩
    have targetChecked : ofNatChecked targetPosition.val = .ok targetIndex :=
      ofNatChecked_ok_iff.mpr ⟨targetValue ▸ targetIndex.toNat_lt, targetValue.symm⟩
    have sourceIs : run.result.validators.data[sourcePosition] =
        { source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal } := by
      have read := getValidator_eq_ok_iff.mp (getValidator_setValidator_self run.writtenOk)
      rw [← sourceValue] at read
      simpa using read
    obtain ⟨limit, limitOk, -⟩ := accepted.churn
    have churn := getConsolidationChurnLimit_of_queueConsolidation computed queued limitOk
    by_cases izar : .izar ≤ fork
    · -- From Izar the cap reads the same two balances, and the target is the same validator.
      obtain ⟨sourceBalance, targetBalance, sourceRead, targetRead, fit, capFits⟩ :=
        accepted.capped izar
      have sumFits : sourceBalance.toNat + targetBalance.toNat < 2 ^ 64 := by omega
      have balances : run.result.balances = state.balances := by
        obtain ⟨_, same⟩ := setValidator_ok run.writtenOk
        simp only [same]
        rfl
      have sourceReads : getBalance run.result sourceIndex = .ok sourceBalance :=
        getBalance_eq_ok_iff.mpr (balances ▸ getBalance_eq_ok_iff.mp sourceRead)
      have targetReads : getBalance run.result targetIndex = .ok targetBalance :=
        getBalance_eq_ok_iff.mpr (balances ▸ getBalance_eq_ok_iff.mp targetRead)
      have targetIs : run.result.validators.data[targetPosition] = target := by
        have apart : targetIndex ≠ sourceIndex := fun same => by
          have one := key_of_findValidatorByPubkey accepted.sourceFirst accepted.sourceAt
          have two := key_of_findValidatorByPubkey accepted.targetFirst accepted.targetAt
          have twice := accepted.sourceAt
          rw [← same, accepted.targetAt, Option.some.injEq] at twice
          exact accepted.different (by rw [← one, ← two, twice])
        have read := (getValidator_setValidator_of_ne run.writtenOk apart).trans
          (getValidator_eq_ok_iff.mpr accepted.targetAt)
        have read := getValidator_eq_ok_iff.mp read
        rw [← targetValue] at read
        simpa using read
      unfold processConsolidationRequest
      simp only [izar, (accepted.current izar).1, (accepted.current izar).2, decide_true,
        Bool.true_and, Bool.or_self, Bool.false_eq_true, Bool.true_or,
        accepted.different, beq_iff_eq, ↓reduceIte, bind, Except.bind, pure, Except.pure,
        liftAccessor, liftArith, Except.mapError, churn, sourceFound, targetFound,
        sourceChecked, targetChecked, sourceIs, targetIs, sourceReads, targetReads, notFar,
        Bool.and_eq_true, addChecked_of_lt sumFits, addChecked_of_lt capFits]
      repeat' split
      all_goals simp_all
    · unfold processConsolidationRequest
      simp only [izar, decide_false, Bool.false_and, Bool.false_or, Bool.false_eq_true,
        accepted.different, beq_iff_eq, ↓reduceIte, bind, Except.bind, pure, Except.pure,
        liftAccessor, liftArith, Except.mapError, churn, sourceFound, targetFound,
        sourceChecked, targetChecked, sourceIs, notFar, Bool.and_eq_true]
      repeat' split
      all_goals simp_all
