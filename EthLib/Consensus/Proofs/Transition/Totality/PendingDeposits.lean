module

public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.Totality.Consolidations
public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositActive
public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositCreditFrame
public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositQueue
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad
import EthLib.Consensus.Proofs.Transition.IzarCapAtDeposit
import Batteries.Data.UInt

/-!
# Proofs: the pending deposits of an epoch succeed under bounds

From Electra the epoch step reads the queue of pending deposits from its front.

It succeeds under bounds on the registry, the amounts and the churn.

The step after it, the pending consolidations, then succeeds too.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- The check of a deposit signature always succeeds, whatever its verdict. -/
theorem isValidDepositSignature_exists_ok (config : Config) (checks : SignatureChecks)
    (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32) (amount : Gwei)
    (signature : Cryptography.Bls.BLSSignature) :
    ∃ valid, isValidDepositSignature config checks pubkey credentials amount signature =
      .ok valid := by
  obtain ⟨domain, domainOk⟩ := computeDomain_total config DOMAIN_DEPOSIT
    config.GENESIS_FORK_VERSION (Vector.replicate 32 0)
  obtain ⟨root, rootOk⟩ := computeSigningRoot_total
    (DepositMessage.mk pubkey credentials amount) (SszType.AlwaysSized.sized _) domain
  simp [isValidDepositSignature, isValidDepositMessageSignature, domainOk, rootOk, liftSsz, bind,
    Except.bind, pure, Except.pure, Except.mapError]

/-- A new validator succeeds in a registry with room, with one entry per validator in each list.

The increment must not be zero, since the effective balance is rounded down to it. -/
theorem addValidatorToRegistry_exists_ok {state : BeaconState preset fork}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    -- The increment of an effective balance is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The balances and the participation flags have one entry for each validator.
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    -- From Altair, the list of scores has one entry for each validator.
    (scored : InactivityScoresMatch state)
    -- The registry is below its limit.
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32) (amount : Gwei) :
    -- Adding the validator of the deposit succeeds.
    ∃ after, addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot
      = .ok after := by
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_trans room preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  unfold BalancesMatch at matched
  -- A list with one entry per validator has room for one more, as the registry has.
  have fits : ∀ size, size = state.validators.data.size →
      withinBound (forkLimit .glamsterdam fork preset.VALIDATOR_REGISTRY_LIMIT.toNat none)
        (size + 1) :=
    fun _ same => withinBound_forkLimit_none fun _ => by omega
  -- The run pushes the new entry onto the end of each list.
  exact ⟨_, addValidatorToRegistry_eq_result
    { index := state.validators.data.size.toUInt64
      indexOk := by simpa using small
      validators := state.validators.push
        (validatorOfDeposit preset fork pubkey credentials amount xmssPubkey vrfRoot)
        (fits _ rfl)
      validatorsOk := rfl
      position := state.validators.data.size
      positionOk := fun _ => rfl
      positionBefore := fun _ => matched.symm
      balances := ⟨state.balances.data.push amount, by rw [Array.size_push]; exact fits _ matched⟩
      balancesOk := fun i => by simp only [Array.getElem?_push, matched]
      previous := fun altair => ⟨(state.previousEpochParticipation altair).data.push 0,
        by rw [Array.size_push]; exact fits _ (sized altair).1⟩
      previousOk := fun altair i => by simp only [Array.getElem?_push, (sized altair).1]
      current := fun altair => ⟨(state.currentEpochParticipation altair).data.push 0,
        by rw [Array.size_push]; exact fits _ (sized altair).2⟩
      currentOk := fun altair i => by simp only [Array.getElem?_push, (sized altair).2]
      scores := fun altair => ⟨(state.inactivityScores altair).data.push 0,
        by rw [Array.size_push]; exact fits _ (scored altair)⟩
      scoresOk := fun altair i => by simp only [Array.getElem?_push, scored altair]
      increment }⟩

/-- A pending deposit succeeds in a registry with room, with a nonzero increment.

From PQ a new validator that the deposit does not register exits at once.

It does so even when a registration already names its index (838e0dff4).

Its withdrawable epoch must then fit in 64 bits. -/
theorem applyPendingDeposit_exists_ok (config : Config) (checks : SignatureChecks)
    {state : BeaconState preset fork} (deposit : PendingDeposit)
    -- The increment is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The balances and the participation flags have one entry for each validator.
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    -- So have the inactivity scores.
    (scored : InactivityScoresMatch state)
    -- The registry is below its limit.
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The sum of the balances plus the amount of the deposit is below `2^64`.
    (funded : balanceSum state + deposit.amount.toNat < 2 ^ 64)
    -- The withdrawal epoch assigned at Izar must fit in 64 bits.
    (exitRoom : .pq ≤ fork →
      (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    -- The deposit succeeds with some `after`.
    ∃ after, applyPendingDeposit config checks state deposit = .ok after := by
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_trans room preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  unfold applyPendingDeposit
  split
  · split
    · exact ⟨_, rfl⟩
    split
    · -- PQ `apply_pending_deposit` at 9b46ad6ce adds the validator with the keys it names.
      rename_i pq
      have index : liftAccessor (getIndexForNewValidator state) =
          .ok state.validators.data.size.toUInt64 := by
        simp [getIndexForNewValidator, ofNatChecked_of_lt small, liftArith, liftAccessor,
          Except.mapError]
      obtain ⟨added, addedOk⟩ := addValidatorToRegistry_exists_ok
        (xmssPubkey := computeValidatorDepositPubkey deposit.pubkey.bytes
          deposit.withdrawalCredentials)
        (vrfRoot := computeDepositVrfRoot deposit.pubkey.bytes deposit.signature)
        increment matched sized scored room
        (validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials)
        deposit.withdrawalCredentials deposit.amount
      -- A legacy deposit exits its validator at once, which reads its withdrawable epoch.
      have withdrawableOk := addChecked_of_lt (a := computeEpochAtSlot preset added.slot)
        (b := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY) (by
          rw [addValidatorToRegistry_slot addedOk]
          exact exitRoom pq)
      -- The new validator sits at the old size of the registry.
      have modSize : state.validators.data.size % 18446744073709551616 =
          state.validators.data.size := Nat.mod_eq_of_lt (by omega)
      have inside : state.validators.data.size < added.validators.data.size := by
        rw [addValidatorToRegistry_validators_eq_push addedOk, Array.size_push]
        omega
      have foundNew : getValidator added (UInt64.ofNat state.validators.data.size) =
          .ok (validatorOfDeposit preset fork
            (validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials)
            deposit.withdrawalCredentials deposit.amount
            (computeValidatorDepositPubkey deposit.pubkey.bytes deposit.withdrawalCredentials)
            (computeDepositVrfRoot deposit.pubkey.bytes deposit.signature)) := by
        rw [getValidator_eq_ok_iff, addValidatorToRegistry_validators_eq_push addedOk]
        simp [modSize]
      simp only [index, addedOk, bind, Except.bind]
      split
      · exact ⟨_, rfl⟩
      · simp [getCurrentEpoch, withdrawableOk, liftArith, liftAccessor, Except.mapError, foundNew,
          BeaconState.setValidator, modSize, inside]
    obtain ⟨valid, validOk⟩ := isValidDepositSignature_exists_ok config checks deposit.pubkey
      deposit.withdrawalCredentials deposit.amount deposit.signature
    simp only [validOk, bind, Except.bind]
    cases valid
    · exact ⟨_, rfl⟩
    · exact addValidatorToRegistry_exists_ok increment matched sized scored room _ _ _
  · rename_i position found
    unfold depositTargetPosition at found
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have converted := ofNatChecked_of_lt (Nat.lt_trans inside small)
    have toNat : position.toUInt64.toNat = position := by
      simpa using Nat.lt_trans inside small
    unfold BalancesMatch at matched
    have insideBalances : position.toUInt64.toNat < state.balances.data.size := by omega
    have le := balance_le_balanceSum state insideBalances
    have raised : increaseBalance state position.toUInt64 deposit.amount = .ok _ :=
      increaseBalance_eq_ok_iff.mpr ⟨insideBalances, by omega, rfl⟩
    simp only [liftAccessor, liftArith, converted, Except.mapError, bind, Except.bind, raised]
    exact ⟨_, rfl⟩

/-- A new validator keeps one entry for each validator in the flags and the scores.

From Altair, it appends one entry to each list, and before Altair there are no such lists. -/
theorem addValidatorToRegistry_matches {state after : BeaconState preset fork}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot
      = .ok after)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state) :
    ParticipationMatches after ∧ InactivityScoresMatch after := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  -- A list with one entry per validator, with the new entry at the end, keeps one per validator.
  have grows {α : Type} {list list' : Array α} {value : α}
      (written : ∀ i, list'[i]? = if i = state.validators.data.size then some value else list[i]?)
      (full : list.size = state.validators.data.size) :
      list'.size = run.validators.data.size := by
    have pushed : list' = list.push value :=
      Array.ext_getElem? fun i => by rw [written, Array.getElem?_push, full]
    rw [pushed, run.validatorsOk, Array.size_push, Array.size_push, full]
  exact ⟨fun altair => ⟨grows (run.previousOk altair) (sized altair).1,
      grows (run.currentOk altair) (sized altair).2⟩,
    fun altair => grows (run.scoresOk altair) (scored altair)⟩

/-- A pending deposit keeps one entry for each validator in the flags and the scores. -/
theorem applyPendingDeposit_matches {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state) :
    ParticipationMatches after ∧ InactivityScoresMatch after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨_, added, addedOk, same | ⟨_, _, _, -, -, -, -, set⟩⟩
  · exact ⟨sized, scored⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨sized, scored⟩
  · subst same
    have kept := addValidatorToRegistry_matches addedOk sized scored
    exact kept
  -- An exit at once writes one validator, so it keeps the lists and the size of the registry.
  · obtain ⟨sizedAdded, scoredAdded⟩ := addValidatorToRegistry_matches addedOk sized scored
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨fun altair => by simpa [BeaconState.putValidator] using sizedAdded altair,
      fun altair => by simpa [BeaconState.putValidator] using scoredAdded altair⟩

/-- A pending deposit keeps the slot, so the current epoch. -/
private theorem applyPendingDeposit_slot {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    after.slot = state.slot := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨_, added, addedOk, same | ⟨_, _, _, -, -, -, -, set⟩⟩
  · rfl
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    rfl
  · rw [same]
    exact addValidatorToRegistry_slot addedOk
  · obtain ⟨_, rfl⟩ := setValidator_ok set
    exact (addValidatorToRegistry_slot addedOk :)

/-- The pending deposits of an epoch keep one entry for each validator in the flags and scores. -/
theorem processPendingDeposits_matches {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state) :
    ParticipationMatches after ∧ InactivityScoresMatch after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have flags := foldlM_ok_invariant
    (fun s : BeaconState preset fork => ParticipationMatches s ∧ InactivityScoresMatch s)
    (fun _ _ _ before step => applyPendingDeposit_matches step before.1 before.2) ⟨sized, scored⟩
    run.applies
  exact flags

/-- A pass over the pending deposits succeeds under bounds on what it may still read. -/
private theorem passPendingDeposits_exists_ok
    -- The configuration, the checks, the stop condition, the next epoch and the churn available.
    (config : Config) (checks : SignatureChecks)
    (stop : PendingDeposit → Bool) (nextEpoch : Epoch) (available : Gwei)
    (applyOne : BeaconState preset fork → PendingDeposit → Except TransitionError
      (BeaconState preset fork))
    (ready : BeaconState preset fork → List PendingDeposit → Nat → Prop)
    (smallState : ∀ s d ds c, ready s (d :: ds) c → s.validators.data.size < 2 ^ 64)
    (postpone : ∀ s d ds c, ready s (d :: ds) c → ready s ds (c + 1))
    (creditHead : ∀ s d ds c, c < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat →
      ready s (d :: ds) c → ∃ t, applyOne s d = .ok t ∧ ready t ds (c + 1)) :
    -- For the deposits left, a state, the churn used, the count read and those postponed.
    ∀ (deposits : List PendingDeposit) (state : BeaconState preset fork) (processed : Gwei)
      (count : Nat) (postponed : Array PendingDeposit),
      -- The state is ready for the deposits left at that count.
      ready state deposits count →
      -- The churn used plus the amounts left is below `2^64`.
      processed.toNat + pendingAmount deposits < 2 ^ 64 →
      -- The pass succeeds.
      ∃ pass, passPendingDeposits config checks stop nextEpoch available state processed count
        postponed deposits applyOne = .ok pass
  | [], _, _, _, _, _, _ => ⟨_, rfl⟩
  | deposit :: rest, state, processed, count, postponed, prepared, used => by
    have small := smallState _ _ _ _ prepared
    have split : pendingAmount (deposit :: rest) = deposit.amount.toNat + pendingAmount rest := by
      simp [pendingAmount]
    rw [split] at used
    unfold passPendingDeposits
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · exact ⟨_, rfl⟩
    rename_i continues
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at continues
    have status : liftAccessor (depositTargetStatus state nextEpoch deposit.pubkey
        deposit.withdrawalCredentials) =
        .ok (match state.validators.data.find?
            (·.pubkey == validatorDepositRecordPubkey fork deposit.pubkey
                deposit.withdrawalCredentials) with
          | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
              decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
          | none => (false, false)) := by
      rw [depositTargetStatus_eq small]
      rfl
    rw [status]
    generalize (match state.validators.data.find?
          (·.pubkey == validatorDepositRecordPubkey fork deposit.pubkey
              deposit.withdrawalCredentials) with
          | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
              decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
          | none => (false, false)) = tests
    obtain ⟨exited, withdrawn⟩ := tests
    -- A deposit that the pass credits keeps the bounds for the deposits after it.
    have credit : ∀ processed' : Gwei, processed'.toNat + pendingAmount rest < 2 ^ 64 →
        ∃ next, applyOne state deposit = .ok next ∧
          ∃ pass, passPendingDeposits config checks stop nextEpoch available next processed'
            (count + 1) postponed rest applyOne = .ok pass := by
      intro processed' fits
      obtain ⟨next, nextOk, restReady⟩ := creditHead _ _ _ _ continues.2 prepared
      exact ⟨next, nextOk, passPendingDeposits_exists_ok config checks stop nextEpoch available
        applyOne ready smallState postpone creditHead rest next processed' (count + 1) postponed
        restReady fits⟩
    cases withdrawn
    · cases exited
      · have summed : liftAccessor (liftArith (addChecked processed deposit.amount)) =
            .ok (processed + deposit.amount) := by
          simp [addChecked_of_lt (by omega : processed.toNat + deposit.amount.toNat < 2 ^ 64),
            liftAccessor, liftArith, Except.mapError]
        have value : (processed + deposit.amount).toNat = processed.toNat + deposit.amount.toNat :=
          toNat_add_of_lt (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, summed]
        split
        · exact ⟨_, rfl⟩
        · obtain ⟨next, nextOk, pass, passOk⟩ := credit (processed + deposit.amount) (by omega)
          simp only [nextOk, passOk]
          exact ⟨_, rfl⟩
      · obtain ⟨pass, passOk⟩ := passPendingDeposits_exists_ok config checks stop nextEpoch
          available applyOne ready smallState postpone creditHead rest state processed (count + 1)
          (postponed.push deposit) (postpone _ _ _ _ prepared) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, passOk]
        exact ⟨_, rfl⟩
    · obtain ⟨next, nextOk, pass, passOk⟩ := credit processed (by omega)
      simp only [↓reduceIte, nextOk, passOk]
      exact ⟨_, rfl⟩

/-- From Electra, the cap on the churn of pending deposits, which Gloas changes. -/
def depositChurnCap (config : Config) (fork : Base.Fork) : Nat :=
  if .glamsterdam ≤ fork then config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
  else config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- When the churn of deposits succeeds, it is at most the cap of its fork. -/
theorem depositChurnLimitAtFork_le_cap {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} (computed : depositChurnLimitAtFork config state = .ok churn) :
    churn.toNat ≤ depositChurnCap config fork := by
  unfold depositChurnLimitAtFork at computed
  unfold depositChurnCap
  split at computed
  · simp only [getActivationChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    rw [UInt64.min_def]
    split <;> rename_i chosen <;> simp only [UInt64.le_iff_toNat_le] at chosen <;> omega
  · simp only [getActivationExitChurnLimit, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    rw [UInt64.min_def]
    split <;> rename_i chosen <;> simp only [UInt64.le_iff_toNat_le] at chosen <;> omega

/-- The total active balance succeeds when the effective balances sum below `2^64`.

It reads only the current epoch.

From PQ the attesting set of that epoch must be held, with each member a registry position. -/
private theorem getTotalActiveBalance_exists_of_current {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (active : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state),
      i.toNat < state.validators.data.size)
    (held : AttestingSetHeld state (getCurrentEpoch state)) :
    ∃ total, getTotalActiveBalance state = .ok total := by
  -- The marked balances are at most the sum of all effective balances.
  have marked : sumMarked state.validators.data (markIndices state.validators.data.size
      (getActiveValidatorIndices state (getCurrentEpoch state))) ≤ effectiveBalanceSum state := by
    rw [sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
    refine sum_map_le_sum_map fun j _ => ?_
    split <;> omega
  rw [getTotalActiveBalance, getActiveValidatorIndicesChecked_of_within within held]
  exact ⟨_, getTotalBalance_ok_iff.mpr ⟨active, Nat.lt_of_le_of_lt marked summed, rfl⟩⟩

/-- The churn of deposits succeeds under bounds on the registry, with nonzero divisors.

The churn reads the total active balance at the current epoch.

From PQ that read needs the attesting set of that epoch held, with each member a registry position.
-/
theorem depositChurnLimitAtFork_exists_ok (config : Config) {state : BeaconState preset fork}
    -- The churn quotient of deposits is not 0.
    (quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    -- The increment is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The effective balances sum below `2^64`.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    (active : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state),
      i.toNat < state.validators.data.size)
    (held : AttestingSetHeld state (getCurrentEpoch state)) :
    -- The churn of deposits is some `churn`.
    ∃ churn, depositChurnLimitAtFork config state = .ok churn ∧
      -- It is at most the cap of the fork.
      churn.toNat ≤ depositChurnCap config fork := by
  obtain ⟨total, totalOk⟩ := getTotalActiveBalance_exists_of_current within summed active held
  suffices exists_ok : ∃ churn, depositChurnLimitAtFork config state = .ok churn by
    obtain ⟨churn, churnOk⟩ := exists_ok
    exact ⟨churn, churnOk, depositChurnLimitAtFork_le_cap churnOk⟩
  -- Each churn is the rounded share of the total, up to its cap.
  have rounded (share : Gwei) := (roundToIncrement_ok_iff (amount := share)).mpr ⟨increment, rfl⟩
  unfold depositChurnLimitAtFork
  split <;> rename_i gloas <;> simp only [gloas, ↓reduceIte] at quotient
  · exact ⟨_, bind_ok_iff.mpr
      ⟨_, getExitChurnLimit_ok_iff.mpr ⟨total, totalOk, quotient, rounded _⟩, rfl⟩⟩
  · exact ⟨_, bind_ok_iff.mpr
      ⟨_, getBalanceChurnLimit_ok_iff.mpr ⟨total, totalOk, quotient, rounded _⟩, rfl⟩⟩

/-- From Electra, the pending deposits carry at most the churn carried before plus a cap.

The cap is that of the churn of deposits of its fork. -/
theorem processPendingDeposits_depositBalanceToConsume_le {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    (after.depositBalanceToConsume electra).toNat ≤
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork := by
  obtain ⟨_, _, _, _, _, _, churnOk, availableOk, _, _, _, _, _, carriedEq⟩ :=
    processPendingDeposits_pass computed
  have capped := depositChurnLimitAtFork_le_cap churnOk
  have value := (addChecked_ok_iff.mp (mapError_ok_iff.mp availableOk)).2
  rw [carriedEq]
  split <;> omega

/-- The fields of a state that the pending consolidations keep, beside the registry. -/
private def ConsolidationFields (state after : BeaconState preset fork) : Prop :=
  after.previousEpochParticipation = state.previousEpochParticipation ∧
    after.currentEpochParticipation = state.currentEpochParticipation ∧
    after.inactivityScores = state.inactivityScores ∧
    after.pendingDeposits = state.pendingDeposits ∧
    after.depositBalanceToConsume = state.depositBalanceToConsume ∧
    after.historicalSummaries = state.historicalSummaries ∧
    after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots

private theorem ConsolidationFields.trans {state middle after : BeaconState preset fork}
    (one : ConsolidationFields state middle) (two : ConsolidationFields middle after) :
    ConsolidationFields state after :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, two.2.2.2.2.1.trans one.2.2.2.2.1,
    two.2.2.2.2.2.1.trans one.2.2.2.2.2.1, two.2.2.2.2.2.2.1.trans one.2.2.2.2.2.2.1,
    two.2.2.2.2.2.2.2.trans one.2.2.2.2.2.2.2⟩

/-- A pass over the pending consolidations changes only the balances. -/
private theorem passPendingConsolidations_fields
    -- The next epoch.
    {nextEpoch : Epoch} :
    -- For a list of consolidations, a state and the result of the pass.
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      -- The pass over the consolidations, from `state`, gives `result`.
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      -- The flags, the scores, the pending deposits, the slashed balances and the history stay.
      ConsolidationFields state result.1
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | consolidation :: rest, state, result, computed => by
    obtain ⟨_, -, ⟨-, _, _, recur, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, _, _, raised, _, _, -, loweredOk, raisedOk, recur, rfl⟩⟩ :=
      passPendingConsolidations_steps computed
    · exact (passPendingConsolidations_fields (consolidations := rest) recur :)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have moved : ConsolidationFields state raised := by
      obtain ⟨_, lowerSet⟩ := decreaseBalance_ok loweredOk
      obtain ⟨_, rfl⟩ := setBalance_ok lowerSet
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raisedOk
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact moved.trans (passPendingConsolidations_fields recur :)

/-- The pending consolidations change only the balances and their own queue.

Before PQ they keep the registry.

From PQ the registry is stated only as `PassRegistry`.

That form lets a target's effective balance change (spec 42111688b).

The pass itself changes none. -/
theorem processPendingConsolidations_fields
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- Two states.
    {state after : BeaconState preset fork}
    -- The pending consolidations take `state` to `after`.
    (computed : processPendingConsolidations state electra = .ok after) :
    -- The registry stays.
    PassRegistry (state.pendingConsolidations electra).data.toList state after ∧
      -- The flags of both epochs and the inactivity scores stay.
      after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation ∧
      after.inactivityScores = state.inactivityScores ∧
      -- The pending deposits and the churn carried for them stay.
      after.pendingDeposits = state.pendingDeposits ∧
      after.depositBalanceToConsume = state.depositBalanceToConsume ∧
      -- The historical summaries stay.
      after.historicalSummaries = state.historicalSummaries ∧
      -- The slashed balances and the historical roots stay.
      after.slashings = state.slashings ∧
      after.historicalRoots = state.historicalRoots := by
  refine ⟨(processPendingConsolidations_kept computed).1, ?_⟩
  obtain ⟨-, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  exact passPendingConsolidations_fields passed

/-- A pending deposit keeps each effective balance within the cap law of its validator. -/
private theorem applyPendingDeposit_capped {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (capped : EffectiveBalancesCapped state) : EffectiveBalancesCapped after := by
  unfold EffectiveBalancesCapped at capped ⊢
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨_, added, addedOk, cases⟩
  · exact capped
  · rw [increaseBalance_validators raised]
    exact capped
  -- The validators added keep the cap law: the old ones, and the new one from its deposit.
  have cappedAdded : ∀ validator ∈ added.validators.data,
      validator.effectiveBalance ≤ capBoundAt preset fork validator := by
    have pushed := addValidatorToRegistry_validators_eq_push addedOk
    intro validator member
    rw [pushed] at member
    rcases Array.mem_push.mp member with old | rfl
    · exact capped validator old
    · exact UInt64.le_trans
        (validatorOfDeposit_effectiveBalance_le_maxEffectiveBalanceAtFork _ _ _)
        (maxEffectiveBalanceAtFork_le_capBoundAt fun izar =>
          getValidatorFromDeposit_maxEffectiveBalance_le_izar izar)
  rcases cases with same | ⟨_, current, _, -, -, read, -, set⟩
  · rw [same]
    exact cappedAdded
  -- An exit at once writes only the epochs of one validator, which the cap law does not read.
  · obtain ⟨_, rfl⟩ := setValidator_ok set
    have currentIn : current ∈ added.validators.data :=
      Array.mem_of_getElem? (getValidator_eq_ok_iff.mp read)
    intro validator member
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
    rcases Array.mem_or_eq_of_mem_set member with old | rfl
    · exact cappedAdded validator old
    · exact cappedAdded current currentIn

/-- From Electra, the pending deposits succeed under bounds on the registry and the amounts. -/
theorem processPendingDeposits_total
    -- The configuration, the signature checks and a state.
    (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The churn quotient of deposits must not be 0.
    (quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    -- The increment must not be 0, since the churn and new effective balances are rounded to it.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The validators plus the pending deposits must be within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The registry has one balance for each validator.
    (matched : BalancesMatch state)
    -- From Altair, each list of participation flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- From Altair, the list of scores has one entry for each validator.
    (scored : InactivityScoresMatch state)
    -- Each effective balance is within the cap law of its validator.
    (capped : EffectiveBalancesCapped state)
    -- The sum of the balances plus the amounts in the queue must be below `2^64`.
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 64)
    -- So must the sum of the effective balances, which the churn reads.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The churn carried from the last epoch plus the cap on the churn of deposits must fit too.
    (churned : (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- The current epoch plus one must fit in 64 bits.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The first slot of the finalized epoch must fit in 64 bits.
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- From PQ the churn reads the total active balance at the current epoch.
    --
    -- That read needs the attesting set of that epoch held, with each member a registry position.
    (active : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state),
      i.toNat < state.validators.data.size)
    (held : AttestingSetHeld state (getCurrentEpoch state))
    -- From Izar a new validator that the deposit does not register exits at once.
    --
    -- It does so even when a registration already names its index (838e0dff4).
    --
    -- Its withdrawable epoch must then fit in 64 bits.
    (exitRoom : .pq ≤ fork →
      (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    -- The pending deposits succeed with some `after`.
    ∃ after, processPendingDeposits config checks state electra = .ok after ∧
      -- The validators plus the pending deposits stay within the limit of the registry.
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      -- There is still one balance for each validator.
      BalancesMatch after ∧
      -- The sum of the balances plus the amounts in the queue does not grow.
      balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state ∧
      -- The registry does not shrink.
      state.validators.data.size ≤ after.validators.data.size ∧
      -- The pending consolidations stay.
      after.pendingConsolidations electra = state.pendingConsolidations electra ∧
      -- The current epoch stays.
      getCurrentEpoch after = getCurrentEpoch state ∧
      -- From Altair each list of flags still has one entry for each validator.
      ParticipationMatches after ∧
      -- From Altair the list of scores still has one entry for each validator.
      InactivityScoresMatch after ∧
      -- The churn carried to the next epoch is at most the churn carried before plus the cap.
      (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork ∧
      -- Each effective balance stays within the cap law of its validator.
      EffectiveBalancesCapped after := by
  have load := loaded
  unfold registryLoad at load
  simp only [electra, ↓reduceDIte] at load
  have within : state.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    omega
  have sums := funded
  unfold pendingDepositSum at sums
  simp only [electra, ↓reduceDIte] at sums
  obtain ⟨churn, churnOk, churnLe⟩ := depositChurnLimitAtFork_exists_ok config quotient
    increment within summed active held
  have nextOk := liftAccessor_liftArith_addChecked_one_ok fits
  have churnOk' : liftAccessor (depositChurnLimitAtFork config state) = .ok churn := by
    simp [churnOk, liftAccessor, Except.mapError]
  -- The churn is at most a cap of the configuration, which Gloas changes.
  have availableOk : liftAccessor (liftArith (addChecked (state.depositBalanceToConsume electra)
      churn)) = .ok (state.depositBalanceToConsume electra + churn) := by
    have added : addChecked (state.depositBalanceToConsume electra) churn =
        .ok (state.depositBalanceToConsume electra + churn) := addChecked_of_lt (by omega)
    simp [added, liftAccessor, liftArith, Except.mapError]
  have slotOk : liftAccessor (liftArith (computeStartSlotAtEpoch preset
      state.finalizedCheckpoint.epoch)) =
      .ok (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH) := by
    simp [computeStartSlotAtEpoch, mulChecked_of_lt finalized, liftAccessor, liftArith,
      Except.mapError]
  -- The pass reads the queue from its front.
  --
  -- A deposit to a known key adds its amount to a balance.
  --
  -- A deposit to a new key with a valid signature adds a validator.
  --
  -- Every amount it credits comes from the queue, and leaves it.
  --
  -- So the bound on the balances plus the queue leaves room for each credit.
  --
  -- The same bound keeps the running total of the amounts that the pass reads below `2^64`.
  --
  -- Each new validator takes the place of a deposit that leaves the queue.
  --
  -- So the bound on the validators plus the pending deposits leaves room for it.
  let ready (s : BeaconState preset fork) (ds : List PendingDeposit) (_ : Nat) :=
    BalancesMatch s ∧ ParticipationMatches s ∧ InactivityScoresMatch s ∧
    s.validators.data.size + ds.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
    balanceSum s + pendingAmount ds < 2 ^ 64 ∧ s.slot = state.slot
  obtain ⟨pass, passOk⟩ := passPendingDeposits_exists_ok config checks
    (depositWaits state (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH))
    (getCurrentEpoch state + 1) (state.depositBalanceToConsume electra + churn)
    (applyPendingDeposit config checks) ready (by
      rintro s d ds c ⟨_, _, _, r, _⟩
      have := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
      omega) (by
      rintro s d ds c ⟨m, p, i, r, f, slot⟩
      simp [pendingAmount] at f
      exact ⟨m, p, i, by simp at r; omega, by unfold pendingAmount; omega, slot⟩) (by
      rintro s d ds c _ ⟨m, p, i, r, f, slot⟩
      simp only [List.length_cons] at r
      have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
      have split : pendingAmount (d :: ds) = d.amount.toNat + pendingAmount ds := by
        simp [pendingAmount]
      rw [split] at f
      -- The pass keeps the slot, so every deposit reads the epoch of the input.
      obtain ⟨t, applied⟩ := applyPendingDeposit_exists_ok config checks d increment m p i
        (by omega) (by omega) (fun pq => by simpa only [getCurrentEpoch, slot] using exitRoom pq)
      have grown := (applyPendingDeposit_validators_size_le_and_mem applied).1
      have raised := balanceSum_applyPendingDeposit_le applied
      have flags := applyPendingDeposit_matches applied p i
      exact ⟨t, applied, (applyPendingDeposit_kept applied).1 m, flags.1, flags.2, by omega,
        by omega, (applyPendingDeposit_slot applied).trans slot⟩)
    (state.pendingDeposits electra).data.toList state 0 0 #[]
    ⟨matched, sized, scored, by simpa using load, sums, rfl⟩
    (by simpa using Nat.lt_of_le_of_lt (Nat.le_add_left _ _) sums)
  have used := passPendingDeposits_processed_le passOk (UInt64.zero_le)
  obtain ⟨after, computed⟩ : ∃ after, processPendingDeposits config checks state electra =
      .ok after := by
    unfold processPendingDeposits
    simp only [nextOk, churnOk', availableOk, slotOk, bind, Except.bind, passOk, pure,
      Except.pure]
    have subtracted : subChecked (state.depositBalanceToConsume electra + churn) pass.1.processed =
        .ok (state.depositBalanceToConsume electra + churn - pass.1.processed) :=
      subChecked_ok_iff.mpr ⟨UInt64.le_iff_toNat_le.mp used,
        UInt64.toNat_sub_of_le _ _ used⟩
    split
    · simp only [subtracted, liftAccessor, liftArith, Except.mapError]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have frame := frame_processPendingDeposits computed
  obtain ⟨run, rest⟩ := processPendingDeposits_applied computed
  have flags := processPendingDeposits_matches computed sized scored
  -- Each effective balance is within its cap before, and each deposit keeps it so.
  have bounded := foldlM_ok_invariant (EffectiveBalancesCapped (preset := preset) (fork := fork))
    (fun _ _ _ before step => applyPendingDeposit_capped step before) capped run.applies
  refine ⟨after, computed, (processPendingDeposits_registryLoad_le computed).trans loaded,
    balancesMatch_processPendingDeposits computed matched, ?_, frame.registryGrows, ?_, ?_,
    ?_, ?_, processPendingDeposits_depositBalanceToConsume_le computed, ?_⟩
  · have total := processPendingDeposits_total_le computed
    unfold pendingDepositSum
    simpa only [electra, ↓reduceDIte] using total
  · exact congrFun (processPendingDeposits_pendingConsolidations computed) electra
  · simp only [getCurrentEpoch, frame.slot]
  · exact flags.1
  · exact flags.2
  · subst rest
    exact bounded

/-- The pending deposits succeed under the whole-ring form of the range premise.

Every attesting set in range is sufficient for the members of the current set. -/
theorem processPendingDeposits_total_of_inRange
    -- The configuration, the signature checks and a state.
    (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The churn quotient of deposits must not be 0.
    (quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    -- The increment must not be 0, since the churn and new effective balances are rounded to it.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The validators plus the pending deposits must be within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The registry has one balance for each validator.
    (matched : BalancesMatch state)
    -- From Altair, each list of scores and of participation flags has one entry for each validator.
    (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    -- Each effective balance is within the cap law of its validator.
    (capped : EffectiveBalancesCapped state)
    -- The sum of the balances plus the amounts in the queue must be below `2^64`.
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 64)
    -- So must the sum of the effective balances, which the churn reads.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The churn carried from the last epoch plus the cap on the churn of deposits must fit too.
    (churned : (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- The current epoch plus one must fit in 64 bits.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The first slot of the finalized epoch must fit in 64 bits.
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Every attesting set in range is sufficient for the members of the current one.
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state))
    -- From Izar a new validator that the deposit does not register exits at once.
    --
    -- It does so even when a registration already names its index (838e0dff4).
    --
    -- Its withdrawable epoch must then fit in 64 bits.
    (exitRoom : .pq ≤ fork →
      (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    ∃ after, processPendingDeposits config checks state electra = .ok after ∧
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      BalancesMatch after ∧
      balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state ∧
      -- The registry does not shrink, and the pending consolidations and the current epoch stay.
      state.validators.data.size ≤ after.validators.data.size ∧
      after.pendingConsolidations electra = state.pendingConsolidations electra ∧
      getCurrentEpoch after = getCurrentEpoch state ∧
      -- From Altair each list of scores and of flags still has one entry for each validator.
      ParticipationMatches after ∧ InactivityScoresMatch after ∧
      -- The churn carried to the next epoch is at most the churn carried before plus the cap.
      (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork ∧
      -- Each effective balance stays within the cap law of its validator.
      EffectiveBalancesCapped after :=
  processPendingDeposits_total config checks state electra quotient increment loaded matched sized
    scored capped funded summed churned fits finalized
    (fun _ member => lt_size_of_mem_getActiveValidatorIndices inRange member) held exitRoom

/-- Until PQ, the pending deposits, then the consolidations, succeed under bounds. -/
theorem processPendingBalances_total_of_beforePq
    -- The configuration, the signature checks and a state.
    (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork)
    -- The fork is before PQ.
    (beforePq : fork < .pq)
    -- From Electra, the churn quotient of deposits must not be 0.
    (quotient : .pectra ≤ fork → (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    -- From Electra, the increment must not be 0.
    (increment : .pectra ≤ fork → preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The validators plus the pending deposits must be within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The registry has one balance for each validator.
    (matched : BalancesMatch state)
    -- From Altair, each list of participation flags has one entry for each validator.
    (sized : ParticipationMatches state)
    -- From Altair, the list of scores has one entry for each validator.
    (scored : InactivityScoresMatch state)
    -- Each effective balance is within the cap law of its validator.
    (capped : EffectiveBalancesCapped state)
    -- The sum of the balances plus the amounts in the queue must be below `2^64`.
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 64)
    -- So must the sum of the effective balances, which the churn reads.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- From Electra, the churn carried plus the cap on the churn of deposits must fit too.
    (churned : ∀ electra : .pectra ≤ fork,
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- From Electra, both indices of every queued consolidation must be in the registry.
    (inside : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The current epoch plus one must fit in 64 bits.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The first slot of the finalized epoch must fit in 64 bits.
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- From Izar a legacy deposit exits its new validator at once, at the withdrawable epoch.
    (exitRoom : .pq ≤ fork →
      (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    -- The pending deposits and consolidations succeed with some `after`.
    ∃ after, processPendingBalances config checks state = .ok after ∧
      -- The validators plus the pending deposits stay within the limit of the registry.
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      -- There is still one balance for each validator.
      BalancesMatch after ∧
      -- From Altair each list of flags keeps one entry for each validator.
      ParticipationMatches after ∧
      -- From Altair the list of scores keeps one entry for each validator.
      InactivityScoresMatch after ∧
      -- The sum of the balances plus the amounts in the queue does not grow.
      balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state ∧
      -- The churn carried to the next epoch is at most the churn carried before plus the cap.
      (∀ electra : .pectra ≤ fork, (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork) ∧
      -- Each effective balance stays within the cap law of its validator.
      EffectiveBalancesCapped after := by
  unfold processPendingBalances
  split
  · rename_i electra
    obtain ⟨deposited, depositedOk, loaded', matched', sums, grown, consolidations, epoch,
      sized', scored', carried, bounded⟩ :=
      processPendingDeposits_total config checks state electra (quotient electra)
        (increment electra) loaded matched sized scored capped funded summed (churned electra) fits
        finalized
        (fun _ member => lt_size_of_mem_getActiveValidatorIndices
          (AttestingSetsInRange.of_lt beforePq state) member)
        (AttestingSetHeld.of_lt beforePq state _)
        exitRoom
    obtain ⟨after, afterOk⟩ := processPendingConsolidations_total deposited electra matched'
      (by omega) (by
        rw [consolidations]
        intro consolidation member
        have := inside electra consolidation member
        omega) (by rw [epoch]; exact fits)
    obtain ⟨registry, previous, current, scores, pending, churn, -⟩ :=
      processPendingConsolidations_fields afterOk
    -- Before PQ the pass keeps the registry.
    have validators := registry.1 beforePq
    have summedAfter := (processPendingConsolidations_kept afterOk).2
    refine ⟨after, by simp only [processPendingDepositsAtFork_of_before _ _ _ _ beforePq,
      depositedOk, afterOk, bind, Except.bind], ?_,
      (frame_processPendingConsolidations afterOk).balancesMatch matched', ?_, ?_, ?_, ?_, ?_⟩
    · unfold registryLoad at loaded' ⊢
      rw [validators, pending]
      exact loaded'
    · intro altair
      rw [previous, current, validators]
      exact sized' altair
    · intro altair
      rw [scores, validators]
      exact scored' altair
    · unfold pendingDepositSum at sums ⊢
      rw [summedAfter, pending]
      exact sums
    · intro _
      rw [churn]
      exact carried
    · unfold EffectiveBalancesCapped at bounded ⊢
      rw [validators]
      exact bounded
  -- Before Electra the step returns the state unchanged.
  · rename_i before
    exact ⟨state, rfl, loaded, matched, sized, scored, Nat.le_refl _,
      fun electra => absurd electra before, capped⟩

end EthLib.Consensus
