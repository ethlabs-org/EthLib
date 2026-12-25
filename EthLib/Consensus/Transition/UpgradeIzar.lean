module

public import EthLib.Consensus.LegacyKeccakKeys
public import EthLib.Consensus.Transition.UpgradePq
public import EthLib.Consensus.Transition.IzarConsolidations
public import EthLib.Consensus.Transition.IzarThresholds
public import EthLib.Consensus.Transition.LegacyValidatorExits
public import EthLib.Consensus.Transition.Operations
public import EthLib.Consensus.Transition.EpochUpdates

/-!
# The direct upgrade from Heze to Izar

The state tagged `.pq` has both the Izar registry and the attesting sets.
No intermediate state draws proposers or committees.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

namespace IzarUpgrade

/-- The record stores the request form of the new key and no Heze withdrawal credential. -/
def record (v : IzarValidator) : Validator where
  pubkey := requestPubkey v.pubkey
  withdrawalCredentials := Vector.replicate 32 0
  effectiveBalance := v.effectiveBalance
  slashed := v.slashed
  activationEligibilityEpoch := v.activationEligibilityEpoch
  activationEpoch := v.activationEpoch
  exitEpoch := v.exitEpoch
  withdrawableEpoch := v.withdrawableEpoch
  xmssPubkey := v.pubkey
  vrfRoot := v.vrfRoot
  executionAddress := v.executionAddress
  maxEffectiveBalance := v.maxEffectiveBalance
  version := v.version

/-- A registration counts for every builder with that key if one such builder has no exit. -/
def builderKeys (pre : BeaconState preset .hegota) :
    Std.TreeMap Cryptography.Bls.BLSPubkey XMSSPubkey :=
  let live := (pre.builders (by decide)).data.foldl (init := ({} : Std.TreeSet _)) fun keys b =>
    if b.withdrawableEpoch == FAR_FUTURE_EPOCH then keys.insert b.pubkey else keys
  (pre.builderPqRegistrations (by decide)).data.foldl (init := {}) fun keys r =>
    if live.contains r.builderPubkey then keys.insert r.builderPubkey r.pqData else keys

/-- Unregistered builders exit and their nonzero payments clear, paying out those with quorum. -/
def buildersAndPayments (pre : BeaconState preset .hegota) :
    Except TransitionError (Builders .pq × BuilderPendingPayments preset × BuilderPendingWithdrawals) := do
  let keys := builderKeys pre
  let builders := (pre.builders (by decide)).data.map fun b =>
    let data := keys[b.pubkey]?
    let key := data.getD (LegacyKeccak.computeLegacyXmssPubkey b.pubkey.bytes)
    { b with
      pubkey := requestPubkey key
      xmssPubkey := key
      withdrawableEpoch := if data.isSome then b.withdrawableEpoch
        else min b.withdrawableEpoch (getCurrentEpoch pre) }
  let quorum ← liftAccessor (getBuilderPaymentQuorumThreshold pre)
  let mut withdrawals := (pre.builderPendingWithdrawals (by decide)).data
  let mut payments := (pre.builderPendingPayments (by decide)).elements
  for h : i in [:payments.size] do
    let p := payments[i]
    if p.withdrawal.amount != 0 then
      let b ← paymentBuilder pre p
      if !keys.contains b.pubkey then
        payments := payments.set i BuilderPendingPayment.empty
        if quorum ≤ p.weight then withdrawals := withdrawals.push p.withdrawal
  return (⟨builders⟩, .ofVector payments, ⟨withdrawals⟩)

/-- Compare keys after all finalized self-registrations have overwritten their records. -/
def legacy (old v : Validator) : Bool :=
  v.xmssPubkey == LegacyKeccak.computeLegacyXmssPubkey old.pubkey.bytes

/-- Izar `process_legacy_deposits`, for one deposit of the Heze queue.

`known` holds the last index of each BLS key of the Heze registry.

`created` holds the index of each validator that an earlier deposit of the queue created.

A deposit for a known key tops up that validator.

Any other deposit with BLS withdrawal credentials is dropped.

A further deposit creates a validator that has exited, or tops up the one with its key.

Neither finality nor a signature is checked. -/
def applyLegacyDeposit (config : Config) (known : Std.TreeMap Cryptography.Bls.BLSPubkey Nat)
    (acc : BeaconState preset .pq × Std.TreeMap XMSSPubkey ValidatorIndex)
    (deposit : PendingDeposit) :
    Except TransitionError (BeaconState preset .pq × Std.TreeMap XMSSPubkey ValidatorIndex) := do
  let (state, created) := acc
  if let some position := known[deposit.pubkey]? then
    let index ← liftAccessor (liftArith (ofNatChecked position))
    return (← liftAccessor (increaseBalance state index deposit.amount), created)
  if deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] then return acc
  -- Deposits with different withdrawal credentials get different validators.
  let key := keccakBytes40 ((bytesOfVector
    (deposit.pubkey.bytes ++ deposit.withdrawalCredentials)).push
    LEGACY_DEPOSIT_PUBKEY_DOMAIN)
  if let some index := created[key]? then
    return (← liftAccessor (increaseBalance state index deposit.amount), created)
  let index ← liftAccessor (getIndexForNewValidator state)
  let added ← addValidatorToRegistry state (requestPubkey key)
    deposit.withdrawalCredentials deposit.amount key
    (LegacyKeccak.computeLegacyVrfRoot deposit.pubkey.bytes)
  -- The new validator has exited, so its balance is paid back after the usual delay.
  let epoch := getCurrentEpoch added
  let withdrawableEpoch ←
    liftAccessor (liftArith (addChecked epoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
  let validator ← liftAccessor (getValidator added index)
  let exited ← liftAccessor
    (added.setValidator index { validator with exitEpoch := epoch, withdrawableEpoch })
  return (exited, created.insert key index)

/-- Izar `process_legacy_deposits`: the whole Heze queue applied to the upgraded state, in order.

A later validator with the same BLS key overwrites an earlier one in the dictionary of keys. -/
def processLegacyDeposits (config : Config) (pre : BeaconState preset .hegota)
    (post : BeaconState preset .pq) : Except TransitionError (BeaconState preset .pq) := do
  let known := pre.validators.data.zipIdx.foldl (init := ({} : Std.TreeMap _ Nat))
    fun known (v, i) => known.insert v.pubkey i
  return (← (pre.pendingDeposits (by decide)).data.foldlM (applyLegacyDeposit config known)
    (post, {})).1

/-- Build the state before any transfer. The old queue is read only from `pre`. -/
def initial (config : Config) (pre : BeaconState preset .hegota) (validators : Array Validator)
    (builders : Builders .pq) : Except TransitionError (BeaconState preset .pq) := do
  let n := preset.PTC_SIZE_PQ.toNat
  let committees ← if fits : n ≤ preset.PTC_SIZE.toNat then
    pure ((pre.ptcWindow (by decide)).elements.map fun c => (c.take n).cast (Nat.min_eq_left fits))
  else liftSsz (.error (.count n preset.PTC_SIZE.toNat))
  return {
    genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions := ⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun h => absurd h (by decide)
    eth1DataVotes := fun h => absurd h (by decide)
    eth1DepositIndex := fun h => absurd h (by decide)
    validators := .ofData validators
      (withinBound_forkLimit_none fun h => absurd h (by decide))
    balances := carryList (by decide) pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun h => absurd h (by decide)
    currentEpochAttestations := fun h => absurd h (by decide)
    previousEpochParticipation := fun _ => carryList (by decide) (pre.previousEpochParticipation (by decide))
    currentEpochParticipation := fun _ => carryList (by decide) (pre.currentEpochParticipation (by decide))
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => carryList (by decide) (pre.inactivityScores (by decide))
    currentSyncCommittee := fun h => absurd h.2 (by decide)
    nextSyncCommittee := fun h => absurd h.2 (by decide)
    latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
    latestBlockHash := fun _ => pre.latestBlockHash (by decide)
    nextWithdrawalIndex := fun _ => pre.nextWithdrawalIndex (by decide)
    nextWithdrawalValidatorIndex := fun _ => pre.nextWithdrawalValidatorIndex (by decide)
    historicalSummaries := fun _ => pre.historicalSummaries (by decide)
    depositRequestsStartIndex := fun h => absurd h.2 (by decide)
    depositBalanceToConsume := fun _ => 0
    exitBalanceToConsume := fun _ => pre.exitBalanceToConsume (by decide)
    earliestExitEpoch := fun _ => pre.earliestExitEpoch (by decide)
    consolidationBalanceToConsume := fun _ => pre.consolidationBalanceToConsume (by decide)
    earliestConsolidationEpoch := fun _ => pre.earliestConsolidationEpoch (by decide)
    pendingDeposits := fun _ => ⟨#[], withinBound_zero _⟩
    pendingPartialWithdrawals := fun _ => ⟨#[], withinBound_zero _⟩
    pendingConsolidations := fun _ => ⟨#[], withinBound_zero _⟩
    proposerLookahead := fun _ => Vector.replicate _ 0
    builders := fun _ => builders
    nextWithdrawalBuilderIndex := fun _ => pre.nextWithdrawalBuilderIndex (by decide)
    executionPayloadAvailability := fun _ => pre.executionPayloadAvailability (by decide)
    builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
    builderPendingWithdrawals := fun _ => ⟨#[]⟩
    latestExecutionPayloadBid := fun _ => recastBid .pq (pre.latestExecutionPayloadBid (by decide))
    payloadExpectedWithdrawals := fun _ => (pre.payloadExpectedWithdrawals (by decide)).cast .pq
    ptcWindow := fun _ => .ofVector committees
    validatorPqRegistrations := fun h => absurd h.2 (by decide)
    builderPqRegistrations := fun h => absurd h.2 (by decide)
    attestingSets := fun _ => Vector.replicate _ default
    coreEntryBalance := fun _ => 0 }

end IzarUpgrade

open IzarUpgrade

/-- Upgrade Heze directly to Izar.

Transfer balances before exits, and apply the leftover deposits after them.

Then update effective balances once before drawing attesting sets, proposers and committees. -/
def upgradeToIzar1880 (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .pq) := do
  let epoch ← liftAccessor (liftArith (divChecked pre.slot preset.SLOTS_PER_EPOCH))
  let vs ← upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
    LegacyKeccak.computeLegacyVrfRoot (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre
  let (builders, payments, withdrawals) ← buildersAndPayments pre
  let post ← initial config pre (vs.map record) builders
  let post ← liftAccessor (processConsolidations pre epoch (fun s i => do
    let v ← getValidator s i
    return ⟨v.activationEpoch, v.slashed, v.exitEpoch, legacy (← getValidator pre i) v⟩)
    (fun s i => return (← getValidator s i).maxEffectiveBalance) post)
  let partials ← (pre.pendingPartialWithdrawals (by decide)).data.filterM fun w => do
    return !(← isLegacyValidator LegacyKeccak.computeLegacyXmssPubkey pre vs w.validatorIndex)
  let exited ← liftAccessor (initiateLegacyValidatorExits legacy epoch
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre.validators.data post.validators.data)
  let post ← processLegacyDeposits config pre { post with
    validators := .ofData exited
      (withinBound_forkLimit_none fun h => absurd h (by decide))
    pendingPartialWithdrawals := fun _ => ⟨partials,
      withinBound_forkLimit_none fun h => absurd h (by decide)⟩ }
  let post ← processEffectiveBalanceUpdates post
  let post ← liftAccessor (upgradeAttestingSets config { post with
    builderPendingPayments := fun _ => payments
    builderPendingWithdrawals := fun _ => withdrawals })
  let lookahead ← liftAccessor (initializeProposerLookahead post)
  let post := { post with proposerLookahead := fun _ => lookahead }
  let window ← liftAccessor (redrawUpgradePtcWindow post (by decide))
  return { post with ptcWindow := fun _ => window }

end EthLib.Consensus
