module

public import EthLib.Consensus.Transition.Upgrade
import Std.Data.TreeSet

/-!
# The validator registry at the PQ fork

The [fork specification] keeps BLS identifiers and reads signing keys from Heze's registrations.

[fork specification]: https://github.com/ethlabs-org/consensus-specs/blob/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq/fork.md#new-compute_validators
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- The validator indices with a key registered before the PQ upgrade. -/
def pqRegisteredIndices (pre : BeaconState preset .hegota) : Std.TreeSet Nat :=
  (pre.validatorPqRegistrations (by decide)).data.foldl
    (fun (keys : Std.TreeSet Nat) r => keys.insert r.validatorIndex.toNat) {}

/-- The registered validators that keep an active place at the upgrade. -/
def pqSignerIndices (maxActive : UInt64) (pre : BeaconState preset .hegota)
    (registered : Std.TreeSet Nat) : Std.TreeSet Nat :=
  -- Only registered validators active at the fork compete for places.
  let candidates := pre.validators.data.toList.zipIdx.filter fun (v, i) =>
    registered.contains i && isActiveValidator v (getCurrentEpoch pre)
  let ranked := candidates.mergeSort fun (a, i) (b, j) =>
    if a.effectiveBalance == b.effectiveBalance then i ≤ j
    else a.effectiveBalance > b.effectiveBalance
  (ranked.take maxActive.toNat).foldl
    (fun (indices : Std.TreeSet Nat) entry => indices.insert entry.2) {}

/-- The epoch assignments for one validator at the PQ upgrade. -/
def upgradePqValidator (epoch withdrawabilityDelay : Epoch) (signer registered : Bool)
    (v : Validator) : Except TransitionError Validator := do
  if signer then return v
  if registered then
    return { v with activationEligibilityEpoch := epoch, activationEpoch := FAR_FUTURE_EPOCH }
  if isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
      hasExecutionWithdrawalCredential v then
    return { v with activationEpoch := FAR_FUTURE_EPOCH }
  let withdrawable ← if v.slashed then pure v.withdrawableEpoch else do
    let late ← liftAccessor (liftArith (addChecked epoch withdrawabilityDelay))
    pure (min late v.withdrawableEpoch)
  return { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch := withdrawable }

/-- Select the PQ signers and assign the epochs of validators that do not sign. -/
def computeValidators (maxActive : UInt64) (withdrawabilityDelay : Epoch)
    (pre : BeaconState preset .hegota) : Except TransitionError (Array Validator) := do
  let registered := pqRegisteredIndices pre
  let signers := pqSignerIndices maxActive pre registered
  pre.validators.data.zipIdx.mapM fun (v, i) =>
    upgradePqValidator (getCurrentEpoch pre) withdrawabilityDelay
      (signers.contains i) (registered.contains i) v

/-- Upgrade a Heze state at the PQ boundary, applying the validator assignments in registry order.

The proposers of the upgrade epoch and of the lookahead are drawn again on the upgraded state.

They are drawn as at every later epoch, from the active and the registered reserve validators.

So each of them is registered, and the upgrade fails when no validator is registered.

Spec [4eacf6f86] draws the upgrade lookahead this way.

[4eacf6f86]: https://github.com/ethlabs-org/consensus-specs/blob/4eacf6f863610553dc99d37e8dec863883ba6d7a/specs/_features/pq/fork.md -/
def upgradeToPq (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .pq) := do
  let validators ← computeValidators config.MAX_ACTIVE_VALIDATORS
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre
  let bid := pre.latestExecutionPayloadBid (by decide)
  let window := pre.ptcWindow (by decide)
  let n := preset.PTC_SIZE_PQ.toNat
  let committees ← if fits : n ≤ preset.PTC_SIZE.toNat then
    pure (window.elements.map fun committee => (committee.take n).cast (Nat.min_eq_left fits))
  else liftSsz (.error (.count n preset.PTC_SIZE.toNat))
  let post : BeaconState preset .pq := {
    genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions := ⟨pre.forkVersions.currentVersion, config.PQ_FORK_VERSION, getCurrentEpoch pre⟩
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun before => absurd before (by decide)
    eth1DataVotes := fun before => absurd before (by decide)
    eth1DepositIndex := fun before => absurd before (by decide)
    validators := .ofData validators fun before => absurd before (by decide)
    balances := carryList (by decide) pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun before => absurd before (by decide)
    currentEpochAttestations := fun before => absurd before (by decide)
    previousEpochParticipation := fun _ => carryList (by decide) (pre.previousEpochParticipation (by decide))
    currentEpochParticipation := fun _ => carryList (by decide) (pre.currentEpochParticipation (by decide))
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => carryList (by decide) (pre.inactivityScores (by decide))
    currentSyncCommittee := fun during => absurd during.2 (by decide)
    nextSyncCommittee := fun during => absurd during.2 (by decide)
    latestExecutionPayloadHeader := fun during => absurd during.2 (by decide)
    latestBlockHash := fun _ => pre.latestBlockHash (by decide)
    nextWithdrawalIndex := fun _ => pre.nextWithdrawalIndex (by decide)
    nextWithdrawalValidatorIndex := fun _ => pre.nextWithdrawalValidatorIndex (by decide)
    historicalSummaries := fun _ => pre.historicalSummaries (by decide)
    depositRequestsStartIndex := fun during => absurd during.2 (by decide)
    depositBalanceToConsume := fun _ => pre.depositBalanceToConsume (by decide)
    exitBalanceToConsume := fun _ => pre.exitBalanceToConsume (by decide)
    earliestExitEpoch := fun _ => pre.earliestExitEpoch (by decide)
    consolidationBalanceToConsume := fun _ => pre.consolidationBalanceToConsume (by decide)
    earliestConsolidationEpoch := fun _ => pre.earliestConsolidationEpoch (by decide)
    pendingDeposits := fun _ => carryList (by decide) (pre.pendingDeposits (by decide))
    pendingPartialWithdrawals := fun _ => carryList (by decide) (pre.pendingPartialWithdrawals (by decide))
    pendingConsolidations := fun _ => carryList (by decide) (pre.pendingConsolidations (by decide))
    -- The lookahead is drawn below, on the upgraded registry.
    proposerLookahead := fun _ => Vector.replicate _ 0
    builders := fun _ => pre.builders (by decide)
    nextWithdrawalBuilderIndex := fun _ => pre.nextWithdrawalBuilderIndex (by decide)
    executionPayloadAvailability := fun _ => pre.executionPayloadAvailability (by decide)
    builderPendingPayments := fun _ => pre.builderPendingPayments (by decide)
    builderPendingWithdrawals := fun _ => pre.builderPendingWithdrawals (by decide)
    latestExecutionPayloadBid := fun _ => { bid with blobKzgCommitments := carryList (by decide) bid.blobKzgCommitments }
    payloadExpectedWithdrawals := fun _ => carryList (by decide) (pre.payloadExpectedWithdrawals (by decide))
    ptcWindow := fun _ => .ofVector committees
    validatorPqRegistrations := fun _ => pre.validatorPqRegistrations (by decide)
    builderPqRegistrations := fun _ => pre.builderPqRegistrations (by decide)
    validatorPreregistrations := fun _ => ⟨#[]⟩ }
  -- The proposers of the upgrade epoch and of the lookahead, with the seeds of the Heze state.
  let lookahead ← liftAccessor (initializeProposerLookahead config.PQ_FORK_EPOCH post)
  return { post with proposerLookahead := fun _ => lookahead }

end EthLib.Consensus
