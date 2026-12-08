module

public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.Totality.Consolidations
public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositActive
public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositCreditFrame
public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositQueue
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad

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

/-- An entry added at the end of a list with room succeeds. -/
private theorem setOrAppendList_exists_ok {switch : Base.Fork} {α : Type} {limit : Nat}
    (list : ForkList switch fork α limit) {index : UInt64} (value : α)
    (atEnd : index.toNat = list.data.size) (room : list.data.size + 1 ≤ limit) :
    ∃ next, setOrAppendList list index value = .ok next := by
  simp [setOrAppendList, atEnd, appendWithinLimit, room]

/-- A new validator succeeds in a registry with room, with one entry per validator in each list. -/
theorem addValidatorToRegistry_exists_ok {state : BeaconState preset fork}
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32) (amount : Gwei) :
    ∃ after, addValidatorToRegistry state pubkey credentials amount = .ok after := by
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_trans room preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  unfold addValidatorToRegistry
  split
  · rename_i altair
    have index : getIndexForNewValidator state = .ok state.validators.data.size.toUInt64 := by
      simp [getIndexForNewValidator, ofNatChecked_of_lt small, liftArith, Except.mapError]
    have atEnd : state.validators.data.size.toUInt64.toNat = state.validators.data.size := by
      simpa using small
    obtain ⟨validators, validatorsOk⟩ : ∃ validators, setOrAppendRooted state.validators
        state.validators.data.size.toUInt64
        (getValidatorFromDeposit preset fork pubkey credentials amount) = .ok validators := by
      simp [setOrAppendRooted, atEnd, Nat.succ_le_of_lt room]
    obtain ⟨balances, balancesOk⟩ := setOrAppendList_exists_ok state.balances amount
      (atEnd.trans matched.symm) (by unfold BalancesMatch at matched; omega)
    obtain ⟨previous, previousOk⟩ := setOrAppendList_exists_ok
      (state.previousEpochParticipation altair) 0 (atEnd.trans (sized altair).1.symm)
      (by have := (sized altair).1; omega)
    obtain ⟨current, currentOk⟩ := setOrAppendList_exists_ok
      (state.currentEpochParticipation altair) 0 (atEnd.trans (sized altair).2.symm)
      (by have := (sized altair).2; omega)
    obtain ⟨scores, scoresOk⟩ := setOrAppendList_exists_ok
      (state.inactivityScores altair) 0 (atEnd.trans (scored altair).symm)
      (by have := scored altair; omega)
    simp [addValidatorToRegistryAltair, index, validatorsOk, balancesOk, previousOk, currentOk,
      scoresOk, liftAccessor, bind, Except.bind, pure, Except.pure, Except.mapError]
  · unfold BalancesMatch at matched
    simp [room, matched]

/-- A pending deposit succeeds in a registry with room.

The sum of the balances plus its amount must be below `2^64`.

Each list of the registry must have one entry for each validator. -/
theorem applyPendingDeposit_exists_ok (config : Config) (checks : SignatureChecks)
    {state : BeaconState preset fork} (deposit : PendingDeposit)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (funded : balanceSum state + deposit.amount.toNat < 2 ^ 64) :
    ∃ after, applyPendingDeposit config checks state deposit = .ok after := by
  have small : state.validators.data.size < 2 ^ 64 :=
    Nat.lt_trans room preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  unfold applyPendingDeposit
  split
  · split
    · exact ⟨_, rfl⟩
    obtain ⟨valid, validOk⟩ := isValidDepositSignature_exists_ok config checks deposit.pubkey
      deposit.withdrawalCredentials deposit.amount deposit.signature
    simp only [validOk, bind, Except.bind]
    cases valid
    · exact ⟨_, rfl⟩
    · exact addValidatorToRegistry_exists_ok matched sized scored room _ _ _
  · rename_i position found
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
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey credentials amount = .ok after)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state) :
    ParticipationMatches after ∧ InactivityScoresMatch after := by
  unfold addValidatorToRegistry at computed
  split at computed
  · rename_i altair
    simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨index, indexOk, _, validatorsOk, _, _, _, previousOk, _, currentOk, _, scoresOk,
      rfl⟩ := computed
    have atEnd := (getIndexForNewValidator_ok_iff.mp indexOk).2
    have validators := setOrAppendRooted_size validatorsOk
    have previous := setOrAppendList_size previousOk
    have current := setOrAppendList_size currentOk
    have scores := setOrAppendList_size scoresOk
    have one := (sized altair).1
    have two := (sized altair).2
    have three := scored altair
    refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ?_⟩ <;>
      simp only at validators previous current scores ⊢ <;>
      split at validators <;> split at previous <;> split at current <;>
      split at scores <;> omega
  · split at computed
    · cases computed
      exact ⟨fun altair => absurd altair ‹_›, fun altair => absurd altair ‹_›⟩
    · cases computed

/-- A pending deposit keeps one entry for each validator in the flags and the scores. -/
theorem applyPendingDeposit_matches {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (sized : ParticipationMatches state) (scored : InactivityScoresMatch state) :
    ParticipationMatches after ∧ InactivityScoresMatch after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ⟨sized, scored⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨sized, scored⟩
  · exact addValidatorToRegistry_matches added sized scored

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

/-- A pass over the pending deposits succeeds under bounds on what it may still read.

The validators plus the deposits left must be within the limit of the registry.

The balances plus the amounts left must be below `2^64`, and so must the churn used plus them.

Each list of the registry must have one entry for each validator. -/
private theorem passPendingDeposits_exists_ok (config : Config) (checks : SignatureChecks)
    (stop : PendingDeposit → Bool) (nextEpoch : Epoch) (available : Gwei)
    (applyOne : BeaconState preset fork → PendingDeposit → Except TransitionError
      (BeaconState preset fork))
    (ready : BeaconState preset fork → List PendingDeposit → Nat → Prop)
    (smallState : ∀ s d ds c, ready s (d :: ds) c → s.validators.data.size < 2 ^ 64)
    (postpone : ∀ s d ds c, ready s (d :: ds) c → ready s ds (c + 1))
    (creditHead : ∀ s d ds c, c < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat →
      ready s (d :: ds) c → ∃ t, applyOne s d = .ok t ∧ ready t ds (c + 1)) :
    ∀ (deposits : List PendingDeposit) (state : BeaconState preset fork) (processed : Gwei)
      (count : Nat) (postponed : Array PendingDeposit),
      ready state deposits count →
      processed.toNat + pendingAmount deposits < 2 ^ 64 →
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
    have status : liftAccessor (depositTargetStatus state nextEpoch deposit.pubkey) =
        .ok (match state.validators.data.find? (·.pubkey == deposit.pubkey) with
          | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
              decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
          | none => (false, false)) := by
      rw [depositTargetStatus_eq small]
      rfl
    rw [status]
    generalize (match state.validators.data.find? (·.pubkey == deposit.pubkey) with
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
theorem depositChurnLimit_le_cap {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} (computed : depositChurnLimit config state = .ok churn) :
    churn.toNat ≤ depositChurnCap config fork := by
  unfold depositChurnLimit at computed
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

/-- The churn of deposits succeeds when the effective balances sum below `2^64`.

The registry must stay within its limit, and the churn quotient of deposits must not be 0.

The churn is then at most the cap of its fork. -/
theorem depositChurnLimit_exists_ok (config : Config) {state : BeaconState preset fork}
    (quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ churn, depositChurnLimit config state = .ok churn ∧
      churn.toNat ≤ depositChurnCap config fork := by
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok within summed
  suffices exists_ok : ∃ churn, depositChurnLimit config state = .ok churn by
    obtain ⟨churn, churnOk⟩ := exists_ok
    exact ⟨churn, churnOk, depositChurnLimit_le_cap churnOk⟩
  unfold depositChurnLimit
  split <;> rename_i gloas <;> simp only [gloas, ↓reduceIte] at quotient
  · exact ⟨_, by simp [getActivationChurnLimit, getExitChurnLimit, totalOk, liftArith,
      divChecked, quotient, Except.mapError, bind, Except.bind, pure,
      Except.pure]; rfl⟩
  · exact ⟨_, by simp [getActivationExitChurnLimit, getBalanceChurnLimit, totalOk, liftArith,
      divChecked, quotient, Except.mapError, bind, Except.bind, pure,
      Except.pure]; rfl⟩

/-- From Electra, the pending deposits carry at most the churn carried before plus a cap.

The cap is that of the churn of deposits of its fork. -/
theorem processPendingDeposits_depositBalanceToConsume_le {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    (after.depositBalanceToConsume electra).toNat ≤
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork := by
  obtain ⟨_, _, _, _, _, _, churnOk, availableOk, _, _, _, _, _, carriedEq⟩ :=
    processPendingDeposits_pass computed
  have capped := depositChurnLimit_le_cap churnOk
  have value := (addChecked_ok_iff.mp (mapError_ok_iff.mp availableOk)).2
  rw [carriedEq]
  split <;> omega

/-- A pass over the pending consolidations changes only the balances. -/
private theorem passPendingConsolidations_fields {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      result.1.validators = state.validators ∧
        result.1.previousEpochParticipation = state.previousEpochParticipation ∧
        result.1.currentEpochParticipation = state.currentEpochParticipation ∧
        result.1.inactivityScores = state.inactivityScores ∧
        result.1.pendingDeposits = state.pendingDeposits ∧
        result.1.depositBalanceToConsume = state.depositBalanceToConsume ∧
        result.1.historicalSummaries = state.historicalSummaries ∧
        result.1.slashings = state.slashings ∧ result.1.historicalRoots = state.historicalRoots
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | consolidation :: rest, state, result, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      exact (passPendingConsolidations_fields (consolidations := rest) recur :)
    split at computed
    · cases computed
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    obtain ⟨_, lowerSet⟩ := decreaseBalance_ok (liftAccessor_ok.mp loweredOk)
    obtain ⟨_, rfl⟩ := setBalance_ok lowerSet
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp raisedOk)
    exact (passPendingConsolidations_fields (consolidations := rest) recur :)

/-- The pending consolidations change only the balances and their own queue. -/
theorem processPendingConsolidations_fields {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    after.validators = state.validators ∧
      after.previousEpochParticipation = state.previousEpochParticipation ∧
      after.currentEpochParticipation = state.currentEpochParticipation ∧
      after.inactivityScores = state.inactivityScores ∧
      after.pendingDeposits = state.pendingDeposits ∧
      after.depositBalanceToConsume = state.depositBalanceToConsume ∧
      after.historicalSummaries = state.historicalSummaries ∧
      after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  rename_i passed
  cases computed
  exact passPendingConsolidations_fields passed

/-- A validator from a deposit has an effective balance at most its largest one.

Its largest one reads only its credentials, which it shares with the record it starts from. -/
private theorem getValidatorFromDeposit_capped (pubkey : Cryptography.Bls.BLSPubkey)
    (credentials : Bytes32) (amount : Gwei) :
    (getValidatorFromDeposit preset fork pubkey credentials amount).effectiveBalance ≤
      withdrawalMaxEffectiveBalance preset fork
        (getValidatorFromDeposit preset fork pubkey credentials amount) := by
  simp only [getValidatorFromDeposit, withdrawalMaxEffectiveBalance, getMaxEffectiveBalance,
    hasCompoundingWithdrawalCredential]
  exact Std.min_le_right

/-- A validator from a deposit has an effective balance at most the amount of the deposit. -/
theorem getValidatorFromDeposit_effectiveBalance_le (pubkey : Cryptography.Bls.BLSPubkey)
    (credentials : Bytes32) (amount : Gwei) :
    (getValidatorFromDeposit preset fork pubkey credentials amount).effectiveBalance ≤ amount := by
  have mod : amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount := Base.Uint64.mod_le _ _
  exact UInt64.le_trans Std.min_le_left (UInt64.sub_le mod)

/-- A PQ deposit that creates a validator either books its bid or starts its exit. -/
private theorem newDepositPq_total {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit}
    {first : Epoch} {remaining : Nat} {R : Nat}
    (unknown : state.validators.data.findIdx? (·.pubkey == d.pubkey) = none)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (summed : effectiveBalanceSum state + d.amount.toNat < 2 ^ 64)
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (delay : (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64)
    (reserve : (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat
      + remaining < 2 ^ 64)
    (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    -- The active total after the new validator is at most `R`.
    (active : ∀ {added : BeaconState preset fork},
      addValidatorToRegistry state d.pubkey d.withdrawalCredentials d.amount = .ok added →
      ∀ total, getTotalActiveBalance added = .ok total → total.toNat ≤ R)
    (booking : let bid := (getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials
        d.amount).effectiveBalance.toNat
      (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
        bid / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 + remaining < 2 ^ 64 ∧
      bid + R / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2 ^ 64) :
    ∃ after, applyPendingDepositPq config checks state pq d = .ok after ∧
      (max (after.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
        remaining < 2 ^ 64 := by
  obtain ⟨valid, sig⟩ := isValidDepositSignature_exists_ok config checks d.pubkey
    d.withdrawalCredentials d.amount d.signature
  obtain ⟨creates, verdict⟩ : ∃ creates, PqDepositIdentity.createsValidator config checks d =
      .ok creates := by
    unfold PqDepositIdentity.createsValidator
    split
    · exact ⟨false, rfl⟩
    split
    · exact ⟨true, rfl⟩
    · exact ⟨valid, sig⟩
  unfold applyPendingDepositPq
  simp only [unknown, verdict, bind, Except.bind]
  cases creates
  · exact ⟨_, rfl, reserve⟩
  obtain ⟨added, addedOk⟩ := addValidatorToRegistry_exists_ok matched sized scored room
    d.pubkey d.withdrawalCredentials d.amount
  let v := getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount
  have pushed := addValidatorToRegistry_validators_eq_push addedOk
  have small := Nat.lt_trans room preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  let index := state.validators.data.size.toUInt64
  have nat : index.toNat = state.validators.data.size := toNat_toUInt64 small
  have inside : index.toNat < added.validators.data.size := by rw [nat, pushed]; simp
  have idx : liftAccessor (getIndexForNewValidator state) = .ok index := by
    simp [getIndexForNewValidator, ofNatChecked_of_lt small, liftAccessor, liftArith,
      Except.mapError, index]
  have read : liftAccessor (getValidator added index) = .ok v := by
    simp [getValidator, pushed, nat, liftAccessor, Except.mapError, v]
  have queue : added.earliestConsolidationEpoch = state.earliestConsolidationEpoch := by
    unfold addValidatorToRegistry at addedOk
    simp only [show .altair ≤ fork from Nat.le_trans (by decide) pq, ↓reduceDIte,
      addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at addedOk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := addedOk
    rfl
  have held : (max (added.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
      remaining < 2 ^ 64 := by rw [queue]; exact reserve
  simp only [↓reduceIte, idx, addedOk, read]
  have exitOk : ∃ t, (do
      let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch state)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := w })) = .ok t ∧
      (max (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
        remaining < 2 ^ 64 := by
    simp only [addChecked_of_lt delay, liftAccessor, liftArith, Except.mapError, bind,
      Except.bind, BeaconState.setValidator, inside, ↓reduceDIte]
    exact ⟨_, rfl, held⟩
  split
  · rename_i eligible
    have growth : effectiveBalanceSum added ≤ effectiveBalanceSum state + d.amount.toNat := by
      have le := UInt64.le_iff_toNat_le.mp (getValidatorFromDeposit_effectiveBalance_le
        (preset := preset) (fork := fork) d.pubkey d.withdrawalCredentials d.amount)
      unfold effectiveBalanceSum at summed ⊢
      rw [pushed, Array.toList_push, List.map_append, List.sum_append_nat]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
    have within : added.RegistryWithinLimit := by
      unfold BeaconState.RegistryWithinLimit; rw [pushed, Array.size_push]; omega
    obtain ⟨rate, _, rateOk, -⟩ := PqDeposits.consolidationChurn_total pq quotient within
      (growth.trans_lt summed)
    obtain ⟨after, won, booked, bound⟩ := PqDeposits.replaceSmallest_total
      (forkEpoch := config.PQ_FORK_EPOCH) (perEpoch := rate) (amount := v.effectiveBalance)
      .newValidator inside held
      (by
        intro enabled _
        have epoch : getCurrentEpoch added = getCurrentEpoch state := by
          simp only [getCurrentEpoch, addValidatorToRegistry_slot addedOk]
        refine ⟨epoch ▸ start, ?_, ?_⟩
        · rw [queue]
          have en := UInt64.lt_iff_toNat_lt.mp enabled
          have div := Nat.div_le_div_left (a := v.effectiveBalance.toNat)
            (show preset.MIN_ACTIVATION_BALANCE.toNat + 1 ≤ rate.toNat by omega) (by omega)
          change _ + v.effectiveBalance.toNat / rate.toNat + 1 + remaining < _
          have h := booking.1; dsimp only [v] at *; omega
        · obtain ⟨total, totalOk, _, _⟩ := getTotalActiveBalance_exists_ok within
            (growth.trans_lt summed)
          have upper : total.toNat ≤ R := active addedOk total totalOk
          have rateEq := rateOk
          have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
          simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, totalOk, liftArith,
            divChecked, quotient, Except.mapError, bind, Except.bind, pure, Except.pure,
            Except.ok.injEq] at rateEq
          rw [← rateEq, toNat_roundToIncrement, UInt64.toNat_div]
          exact (Nat.add_le_add_left ((Nat.sub_le ..).trans
            (Nat.div_le_div_right (c := config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat) upper))
            _).trans booking.2)
    have rate' := liftAccessor_ok.mpr rateOk
    have booked' := liftAccessor_ok.mpr booked
    simp only [rate', v, booked']
    cases won
    · exact exitOk
    · exact ⟨PqDepositIdentity.registerDepositIdentity after (Nat.le_trans (by decide) pq) index d,
        rfl, bound⟩
  · exact exitOk

/-- The active total after a new validator is at most the effective balances plus its amount. -/
private theorem activeTotal_add_le {state added : BeaconState preset fork} {d : PendingDeposit}
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (summed : effectiveBalanceSum state + d.amount.toNat < 2 ^ 64)
    (add : addValidatorToRegistry state d.pubkey d.withdrawalCredentials d.amount = .ok added)
    (total : Gwei) (totalOk : getTotalActiveBalance added = .ok total) :
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (effectiveBalanceSum state + d.amount.toNat) := by
  have pushed := addValidatorToRegistry_validators_eq_push add
  have growth : effectiveBalanceSum added ≤ effectiveBalanceSum state + d.amount.toNat := by
    have le := UInt64.le_iff_toNat_le.mp (getValidatorFromDeposit_effectiveBalance_le
      (preset := preset) (fork := fork) d.pubkey d.withdrawalCredentials d.amount)
    unfold effectiveBalanceSum at summed ⊢
    rw [pushed, Array.toList_push, List.map_append, List.sum_append_nat]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
  have within : added.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit; rw [pushed, Array.size_push]; omega
  obtain ⟨other, otherOk, _, floor⟩ := getTotalActiveBalance_exists_ok within
    (growth.trans_lt summed)
  rw [totalOk] at otherOk
  cases otherOk
  rcases floor with rfl | le <;> omega

/-- One PQ credit spends at most one booking allowance and leaves the suffix reserve intact. -/
theorem applyPendingDepositPq_total_of_input {config : Config} (checks : SignatureChecks)
    {state : BeaconState preset fork} (pq : .pq ≤ fork) (d : PendingDeposit)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (funded : balanceSum state + d.amount.toNat < 2 ^ 64)
    (summed : effectiveBalanceSum state + d.amount.toNat < 2 ^ 64)
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (delay : (getCurrentEpoch state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    {first : Epoch} (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    {cap n k : Nat} (caps : ∀ v, (getMaxEffectiveBalance preset v).toNat ≤ cap)
    (cost : cap / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k)
    (reserve : (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
      (n + 1) * k < 2 ^ 64)
    (fits : cap + max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (effectiveBalanceSum state + d.amount.toNat) /
      config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2 ^ 64) :
    ∃ t, applyPendingDepositPq config checks state pq d = .ok t ∧
      (max (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
        n * k < 2 ^ 64 := by
  have allowance : ∀ a ≤ cap, a / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k := by
    intro a le
    exact (Nat.add_le_add_right (Nat.div_le_div_right le) 1).trans cost
  cases found : state.validators.data.findIdx? (·.pubkey == d.pubkey) with
  | none =>
    rw [Nat.succ_mul] at reserve
    apply newDepositPq_total (R := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (effectiveBalanceSum state + d.amount.toNat)) found matched sized scored room summed
      quotient delay (by omega) start
      fun add total ok => activeTotal_add_le room summed add total ok
    let v := getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount
    have capped := getValidatorFromDeposit_capped (preset := preset) (fork := fork) d.pubkey
      d.withdrawalCredentials d.amount
    have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
    simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte] at capped
    have le : v.effectiveBalance.toNat ≤ cap := (UInt64.le_iff_toNat_le.mp capped).trans (caps v)
    have charge := allowance _ le
    change _ + v.effectiveBalance.toNat / _ + 1 + n * k < _ ∧ v.effectiveBalance.toNat + _ ≤ _
    constructor <;> omega
  | some i =>
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have small := inside.trans (room.trans preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt)
    have eq := toNat_toUInt64 small
    have idx : i.toUInt64.toNat < state.validators.data.size := by rwa [eq]
    have bal : i.toUInt64.toNat < state.balances.data.size := by
      unfold BalancesMatch at matched
      omega
    have le := balance_le_balanceSum state bal
    obtain ⟨t, applied, held⟩ := PqDeposits.applyTopUp_total_of_input (index := i.toUInt64)
      (amount := d.amount) pq quotient (Nat.le_of_lt room) (by omega) idx bal (by omega)
      (allowance _ (caps _)) reserve (by
        dsimp only
        intro _ _
        refine ⟨start, ?_⟩
        have bid := UInt64.le_iff_toNat_le.mp (show min
          (roundToIncrement preset (state.balances.data[i.toUInt64.toNat] + d.amount))
          (getMaxEffectiveBalance preset state.validators.data[i.toUInt64.toNat]) ≤ _
          from Std.min_le_right ..)
        exact (Nat.add_le_add (bid.trans (caps _)) (Nat.div_le_div_right
          (max_le_max_left _ (Nat.le_add_right ..)))).trans fits)
    exact ⟨t, by simp [applyPendingDepositPq, found, ofNatChecked_of_lt small, liftAccessor,
      liftArith, Except.mapError, bind, Except.bind, applied], held⟩

/-- One PQ credit spends at most one booking allowance, with the churn room read from the balances.

The bid is at most the balance and the amount.

The churn is at most the active total of the input.

The credits before it add no validator to the active set.

So no bound on a bid by the largest effective balance enters the room of the churn. -/
theorem applyPendingDepositPq_total_of_bids {config : Config} (checks : SignatureChecks)
    {input state : BeaconState preset fork} (pq : .pq ≤ fork) (d : PendingDeposit)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (room : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (funded : balanceSum state + d.amount.toNat < 2 ^ 63)
    (summed : effectiveBalanceSum state + d.amount.toNat < 2 ^ 64)
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (delay : (getCurrentEpoch state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    {first : Epoch} (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    {cap n k : Nat} (caps : ∀ v, (getMaxEffectiveBalance preset v).toNat ≤ cap)
    (cost : cap / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k)
    (reserve : (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
      (n + 1) * k < 2 ^ 64)
    -- The active set of the state is dominated by that of the input of the epoch.
    (dominated : PqDeposits.ActiveDominated (getCurrentEpoch state) input state)
    -- A bid below `2^63` and the churn that the input allows fit in 64 bits.
    (rates : 2 ^ 63 + max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum input) /
      config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2 ^ 64) :
    ∃ t, applyPendingDepositPq config checks state pq d = .ok t ∧
      (max (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
        n * k < 2 ^ 64 := by
  have allowance : ∀ a ≤ cap, a / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k := by
    intro a le
    exact (Nat.add_le_add_right (Nat.div_le_div_right le) 1).trans cost
  have live : (getCurrentEpoch state).toNat + 1 < 2 ^ 64 := by
    have := (computeActivationExitEpoch_ok_iff.mp start).1
    omega
  cases found : state.validators.data.findIdx? (·.pubkey == d.pubkey) with
  | none =>
    rw [Nat.succ_mul] at reserve
    apply newDepositPq_total (R := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (effectiveBalanceSum input)) found matched sized scored room summed quotient delay
      (by omega) start
    · intro added add total ok
      have within : added.RegistryWithinLimit := by
        unfold BeaconState.RegistryWithinLimit
        rw [addValidatorToRegistry_validators_eq_push add, Array.size_push]
        omega
      exact activeTotal_addValidator_le_input dominated live within add ok
    let v := getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount
    have capped := getValidatorFromDeposit_capped (preset := preset) (fork := fork) d.pubkey
      d.withdrawalCredentials d.amount
    have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
    simp only [withdrawalMaxEffectiveBalance, electra, ↓reduceIte] at capped
    have le : v.effectiveBalance.toNat ≤ cap := (UInt64.le_iff_toNat_le.mp capped).trans (caps v)
    have charge := allowance _ le
    have small : v.effectiveBalance.toNat ≤ d.amount.toNat :=
      UInt64.le_iff_toNat_le.mp (getValidatorFromDeposit_effectiveBalance_le
        (preset := preset) (fork := fork) d.pubkey d.withdrawalCredentials d.amount)
    change _ + v.effectiveBalance.toNat / _ + 1 + n * k < _ ∧ v.effectiveBalance.toNat + _ ≤ _
    constructor <;> omega
  | some i =>
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have small := inside.trans (room.trans preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt)
    have eq := toNat_toUInt64 small
    have idx : i.toUInt64.toNat < state.validators.data.size := by rwa [eq]
    have bal : i.toUInt64.toNat < state.balances.data.size := by
      unfold BalancesMatch at matched
      omega
    have le := balance_le_balanceSum state bal
    obtain ⟨t, applied, held⟩ := PqDeposits.applyTopUp_total_of_active (index := i.toUInt64)
      (amount := d.amount) (R := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (effectiveBalanceSum input)) pq quotient (Nat.le_of_lt room) (by omega) idx bal
      (by omega) (fun total ok => PqDeposits.activeTotal_le_of_dominated (Nat.le_of_lt room) rfl
        dominated ok)
      (allowance _ (caps _)) reserve (by
        dsimp only
        intro _ _
        refine ⟨start, ?_⟩
        have bid := UInt64.le_iff_toNat_le.mp (show min
          (roundToIncrement preset (state.balances.data[i.toUInt64.toNat] + d.amount))
          (getMaxEffectiveBalance preset state.validators.data[i.toUInt64.toNat]) ≤
          roundToIncrement preset (state.balances.data[i.toUInt64.toNat] + d.amount)
          from Std.min_le_left ..)
        have rounded := toNat_roundToIncrement preset
          (state.balances.data[i.toUInt64.toNat] + d.amount)
        have added : (state.balances.data[i.toUInt64.toNat] + d.amount).toNat =
            state.balances.data[i.toUInt64.toNat].toNat + d.amount.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega)
    exact ⟨t, by simp [applyPendingDepositPq, found, ofNatChecked_of_lt small, liftAccessor,
      liftArith, Except.mapError, bind, Except.bind, applied], held⟩

/-- A PQ pass succeeds when the input reserves a booking for each deposit it can read. -/
theorem passPendingDepositsPq_total {config : Config} (checks : SignatureChecks)
    (state : BeaconState preset fork) (pq : .pq ≤ fork) (ds : List PendingDeposit)
    (stop : PendingDeposit → Bool) (nextEpoch : Epoch) (available : Gwei)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state) (capped : EffectiveBalancesCapped state)
    (loaded : state.validators.data.size + ds.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (funded : balanceSum state + pendingAmount ds < 2 ^ 64)
    (summed : effectiveBalanceSum state + pendingAmount ds < 2 ^ 64)
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (delay : (getCurrentEpoch state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    {first : Epoch} (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    {cap k : Nat} (caps : ∀ v, (getMaxEffectiveBalance preset v).toNat ≤ cap)
    (cost : cap / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k)
    (reserve : (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
      min ds.length preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * k < 2 ^ 64)
    (fits : cap + max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (effectiveBalanceSum state + pendingAmount ds) /
      config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2 ^ 64) :
    ∃ pass, passPendingDeposits config checks stop nextEpoch available state 0 0 #[] ds
      (fun s => applyPendingDepositPq config checks s pq) = .ok pass := by
  let e : .pectra ≤ fork := Nat.le_trans (by decide) pq
  let limit := preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
  let ready (s : BeaconState preset fork) (rest : List PendingDeposit) (c : Nat) :=
    BalancesMatch s ∧ ParticipationMatches s ∧ InactivityScoresMatch s ∧ EffectiveBalancesCapped s ∧
    s.validators.data.size + rest.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
    balanceSum s + pendingAmount rest < 2 ^ 64 ∧
    effectiveBalanceSum s + pendingAmount rest ≤ effectiveBalanceSum state + pendingAmount ds ∧
    getCurrentEpoch s = getCurrentEpoch state ∧
    (max (s.earliestConsolidationEpoch e) first).toNat + min rest.length (limit-c)*k < 2 ^ 64
  apply passPendingDeposits_exists_ok config checks stop nextEpoch available _ ready
  · rintro s d rest c ⟨_, _, _, _, load, _⟩
    exact (Nat.le_trans (Nat.le_add_right ..) load).trans_lt
      preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  · rintro s d rest c ⟨m, p, i, b, load, f, sum, epoch, held⟩
    have split : pendingAmount (d :: rest) = d.amount.toNat + pendingAmount rest := by
      simp [pendingAmount]
    simp only [split, List.length_cons] at load f sum held
    have less := Nat.mul_le_mul_right k (show min rest.length (limit - (c + 1)) ≤
      min (rest.length + 1) (limit - c) by omega)
    exact ⟨m, p, i, b, by omega, by omega, by omega, epoch, by omega⟩
  · rintro s d rest c below ⟨m, p, i, b, load, f, sum, epoch, held⟩
    have split : pendingAmount (d :: rest) = d.amount.toNat + pendingAmount rest := by
      simp [pendingAmount]
    simp only [split, List.length_cons] at load f sum held
    change c < limit at below
    rw [show min (rest.length + 1) (limit - c) = min rest.length (limit - (c + 1)) + 1 by
      omega] at held
    obtain ⟨t, applied, held'⟩ := applyPendingDepositPq_total_of_input checks pq d m p i (by omega)
      (by omega) (by omega) quotient (epoch ▸ delay) (epoch ▸ start) caps cost held
      ((Nat.add_le_add_left (Nat.div_le_div_right (max_le_max_left _
        (show effectiveBalanceSum s + d.amount.toNat ≤
          effectiveBalanceSum state + pendingAmount ds by omega))) cap).trans fits)
    obtain ⟨m', p', i', b', _, grown, raised, eff, _, slot⟩ :=
      applyPendingDepositPq_prefix_fields applied m p i b
    exact ⟨t, applied, m', p', i', b', by omega, by omega, by omega,
      (by simpa only [getCurrentEpoch, slot] using epoch), held'⟩
  · exact ⟨matched, sized, scored, capped, loaded, funded, le_rfl, rfl,
      by simpa [limit, e] using reserve⟩
  · simpa using Nat.lt_of_le_of_lt (Nat.le_add_left _ _) funded

/-- A PQ pass succeeds when the input reserves a booking for each deposit it can read.

The supply bounds the bids, so the room of the churn needs no cap on a bid.

A bid is at most a balance plus an amount.

The pass leaves the active set of the input dominated.

So the churn is at most the input's total of effective balances. -/
theorem passPendingDepositsPq_total_of_bids {config : Config} (checks : SignatureChecks)
    (state : BeaconState preset fork) (pq : .pq ≤ fork) (ds : List PendingDeposit)
    (stop : PendingDeposit → Bool) (nextEpoch : Epoch) (available : Gwei)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state) (capped : EffectiveBalancesCapped state)
    (loaded : state.validators.data.size + ds.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (funded : balanceSum state + pendingAmount ds < 2 ^ 63)
    (summed : effectiveBalanceSum state + pendingAmount ds < 2 ^ 64)
    (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (delay : (getCurrentEpoch state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    {first : Epoch} (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    {cap k : Nat} (caps : ∀ v, (getMaxEffectiveBalance preset v).toNat ≤ cap)
    (cost : cap / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k)
    (reserve : (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) first).toNat +
      min ds.length preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * k < 2 ^ 64)
    (rates : 2 ^ 63 + max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) /
      config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2 ^ 64) :
    ∃ pass, passPendingDeposits config checks stop nextEpoch available state 0 0 #[] ds
      (fun s => applyPendingDepositPq config checks s pq) = .ok pass := by
  let e : .pectra ≤ fork := Nat.le_trans (by decide) pq
  let limit := preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
  let ready (s : BeaconState preset fork) (rest : List PendingDeposit) (c : Nat) :=
    BalancesMatch s ∧ ParticipationMatches s ∧ InactivityScoresMatch s ∧ EffectiveBalancesCapped s ∧
    s.validators.data.size + rest.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
    balanceSum s + pendingAmount rest < 2 ^ 63 ∧
    effectiveBalanceSum s + pendingAmount rest ≤ effectiveBalanceSum state + pendingAmount ds ∧
    getCurrentEpoch s = getCurrentEpoch state ∧
    (max (s.earliestConsolidationEpoch e) first).toNat + min rest.length (limit-c)*k < 2 ^ 64 ∧
    PqDeposits.ActiveDominated (getCurrentEpoch state) state s
  apply passPendingDeposits_exists_ok config checks stop nextEpoch available _ ready
  · rintro s d rest c ⟨_, _, _, _, load, _⟩
    exact (Nat.le_trans (Nat.le_add_right ..) load).trans_lt
      preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  · rintro s d rest c ⟨m, p, i, b, load, f, sum, epoch, held, dominated⟩
    have split : pendingAmount (d :: rest) = d.amount.toNat + pendingAmount rest := by
      simp [pendingAmount]
    simp only [split, List.length_cons] at load f sum held
    have less := Nat.mul_le_mul_right k (show min rest.length (limit - (c + 1)) ≤
      min (rest.length + 1) (limit - c) by omega)
    exact ⟨m, p, i, b, by omega, by omega, by omega, epoch, by omega, dominated⟩
  · rintro s d rest c below ⟨m, p, i, b, load, f, sum, epoch, held, dominated⟩
    have split : pendingAmount (d :: rest) = d.amount.toNat + pendingAmount rest := by
      simp [pendingAmount]
    simp only [split, List.length_cons] at load f sum held
    change c < limit at below
    rw [show min (rest.length + 1) (limit - c) = min rest.length (limit - (c + 1)) + 1 by
      omega] at held
    have live : (getCurrentEpoch s).toNat + 1 < 2 ^ 64 := by
      have := (computeActivationExitEpoch_ok_iff.mp start).1
      rw [epoch]
      omega
    obtain ⟨t, applied, held'⟩ := applyPendingDepositPq_total_of_bids checks pq d m p i
      (by omega) (by omega) (by omega) quotient (epoch ▸ delay) (epoch ▸ start) caps cost held
      (epoch ▸ dominated) rates
    obtain ⟨m', p', i', b', _, grown, raised, eff, _, slot⟩ :=
      applyPendingDepositPq_prefix_fields applied m p i b
    have kept := applyPendingDepositPq_activeDominated live applied
    rw [epoch] at kept
    exact ⟨t, applied, m', p', i', b', by omega, by omega, by omega,
      (by simpa only [getCurrentEpoch, slot] using epoch), held', dominated.trans kept⟩
  · exact ⟨matched, sized, scored, capped, loaded, funded, le_rfl, rfl,
      by simpa [limit, e] using reserve, PqDeposits.ActiveDominated.refl _ _⟩
  · simpa using Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (funded.trans (by decide))

/-- A pending deposit keeps each effective balance at most the largest one of its validator. -/
private theorem applyPendingDeposit_capped {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator) :
    ∀ validator ∈ after.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact capped
  · rw [increaseBalance_validators raised]
    exact capped
  · rw [addValidatorToRegistry_validators_eq_push added]
    intro validator member
    rcases Array.mem_push.mp member with old | rfl
    · exact capped validator old
    · exact getValidatorFromDeposit_capped _ _ _

/-- From Electra, the pending deposits succeed under bounds on the registry and the amounts.

Afterwards the validators plus the pending deposits stay within the limit of the registry.

There is still one balance for each validator.

The sum of the balances plus the amounts in the queue does not grow. -/
theorem processPendingDeposits_total (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    -- The churn quotient of deposits must not be 0.
    (quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    -- The validators plus the pending deposits must be within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- The registry has one balance for each validator.
    (matched : BalancesMatch state)
    -- From Altair, each list of scores and of participation flags has one entry for each validator.
    (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    -- Each effective balance is within its cap.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator)
    -- The sum of the balances plus the amounts in the queue must be below `2^64`.
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 64)
    -- So must the sum of the effective balances, which the churn reads.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The churn carried from the last epoch plus the cap on the churn of deposits must fit too.
    (churned : (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- The current epoch plus one must fit in 64 bits.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The first slot of the finalized epoch must fit in 64 bits.
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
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
      -- Each effective balance stays at most the largest one of its validator.
      ∀ validator ∈ after.validators.data,
        validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator := by
  have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  have load := loaded
  unfold registryLoad at load
  simp only [electra, ↓reduceDIte] at load
  have within : state.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    omega
  have sums := funded
  unfold pendingDepositSum at sums
  simp only [electra, ↓reduceDIte] at sums
  obtain ⟨churn, churnOk, churnLe⟩ := depositChurnLimit_exists_ok config quotient within
    summed
  have nextOk : liftAccessor (liftArith (addChecked (getCurrentEpoch state) 1)) =
      .ok (getCurrentEpoch state + 1) := by
    have added : addChecked (getCurrentEpoch state) 1 = .ok (getCurrentEpoch state + 1) :=
      addChecked_of_lt (by simpa using fits)
    simp [added, liftAccessor, liftArith, Except.mapError]
  have churnOk' : liftAccessor (depositChurnLimit config state) = .ok churn := by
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
    balanceSum s + pendingAmount ds < 2 ^ 64
  obtain ⟨pass, passOk⟩ := passPendingDeposits_exists_ok config checks
    (depositWaits state (state.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH))
    (getCurrentEpoch state + 1) (state.depositBalanceToConsume electra + churn)
    (applyPendingDeposit config checks) ready (by
      rintro s d ds c ⟨_, _, _, r, _⟩; omega) (by
      rintro s d ds c ⟨m, p, i, r, f⟩
      simp [pendingAmount] at f
      exact ⟨m, p, i, by simp at r; omega, by unfold pendingAmount; omega⟩) (by
      rintro s d ds c _ ⟨m, p, i, r, f⟩
      simp only [List.length_cons] at r
      have split : pendingAmount (d :: ds) = d.amount.toNat + pendingAmount ds := by
        simp [pendingAmount]
      rw [split] at f
      obtain ⟨t, applied⟩ := applyPendingDeposit_exists_ok config checks d m p i (by omega)
        (by omega)
      have grown := (applyPendingDeposit_validators_size_le_and_mem applied).1
      have raised := balanceSum_applyPendingDeposit_le applied
      have flags := applyPendingDeposit_matches applied p i
      exact ⟨t, applied, (applyPendingDeposit_kept applied).1 m, flags.1, flags.2, by omega,
        by omega⟩) (state.pendingDeposits electra).data.toList state 0 0 #[]
    ⟨matched, sized, scored, by simpa using load, sums⟩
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
  have bounded := foldlM_ok_invariant
    (fun s : BeaconState preset fork => ∀ validator ∈ s.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator)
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

/-- From Electra until PQ, the pending deposits and then the pending consolidations succeed under bounds.

The bounds are those of the pending deposits.

Both indices of every queued consolidation must also be in the registry.

From Electra, the churn quotient of deposits must not be 0.

Before Electra the step returns the state unchanged.

The state after it keeps the bounds that the pending deposits keep. -/
theorem processPendingBalances_total_of_beforePq (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (beforePq : fork < .pq)
    -- From Electra, the churn quotient of deposits must not be 0.
    (quotient : .pectra ≤ fork → (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0)
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (matched : BalancesMatch state) (sized : ParticipationMatches state)
    (scored : InactivityScoresMatch state)
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator)
    (funded : balanceSum state + pendingDepositSum state < 2 ^ 64)
    (summed : effectiveBalanceSum state < 2 ^ 64)
    (churned : ∀ electra : .pectra ≤ fork,
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    (inside : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    (finalized : state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    ∃ after, processPendingBalances config checks state = .ok after ∧
      -- The state after it keeps the registry within its limit and one balance for each validator.
      registryLoad after ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧ BalancesMatch after ∧
      -- From Altair each list of scores and of flags keeps one entry for each validator.
      ParticipationMatches after ∧ InactivityScoresMatch after ∧
      -- The sum of the balances plus the amounts in the queue does not grow.
      balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state ∧
      -- The churn carried to the next epoch is at most the churn carried before plus the cap.
      (∀ electra : .pectra ≤ fork, (after.depositBalanceToConsume electra).toNat ≤
        (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork) ∧
      -- Each effective balance stays at most the largest one of its validator.
      ∀ validator ∈ after.validators.data,
        validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator := by
  unfold processPendingBalances
  split
  · rename_i electra
    obtain ⟨deposited, depositedOk, loaded', matched', sums, grown, consolidations, epoch,
      sized', scored', carried, bounded⟩ :=
      processPendingDeposits_total config checks state electra (quotient electra) loaded matched
        sized scored capped funded summed (churned electra) fits finalized
    obtain ⟨after, afterOk⟩ := processPendingConsolidations_total deposited electra matched'
      (by omega) (by
        rw [consolidations]
        intro consolidation member
        have := inside electra consolidation member
        omega) (by rw [epoch]; exact fits)
    obtain ⟨validators, previous, current, scores, pending, churn, -⟩ :=
      processPendingConsolidations_fields afterOk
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
    · rw [validators]
      exact bounded
  · rename_i before
    exact ⟨state, rfl, loaded, matched, sized, scored, Nat.le_refl _,
      fun electra => absurd electra before, capped⟩

end EthLib.Consensus
