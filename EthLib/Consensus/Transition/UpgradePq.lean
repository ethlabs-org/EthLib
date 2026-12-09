module

public import EthLib.Consensus.AttestingSets
public import EthLib.Consensus.Transition.Upgrade
public import EthLib.Consensus.Transition.UpgradeMerge
import Std.Data.TreeSet

/-!
# The validator registry at the PQ fork

The [fork specification] keeps BLS identifiers and reads signing keys from Heze's registrations.

It also forms the attesting sets of the upgrade epoch and the next, as `upgrade_to_pq` at the WIP
mirror of pq-fast/gloas-min-ring 0ea9ee01d does.

[fork specification]: https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#new-compute_validators
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- The validator indices with a key registered before the PQ upgrade. -/
def pqRegisteredIndices (pre : BeaconState preset .hegota) : Std.TreeSet Nat :=
  (pre.validatorPqRegistrations (by decide)).data.foldl
    (fun (keys : Std.TreeSet Nat) r => keys.insert r.validatorIndex.toNat) {}

/-- The epochs of one validator at the PQ upgrade, as `compute_validators` at spec [488ade24c]
assigns them.

A registered validator is active from the upgrade if it was not yet and its eligibility epoch is
finalized; otherwise it waits as an entrant.

An unregistered validator that is active, not exiting and has an execution withdrawal address stays
active, outside the attesting set; every other is exited.

[488ade24c]: https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/fork.md#new-compute_validators
-/
def upgradePqValidator (epoch finalized withdrawabilityDelay : Epoch) (registered : Bool)
    (v : Validator) : Except TransitionError Validator := do
  if registered then
    if v.activationEligibilityEpoch ≤ finalized then
      return { v with activationEpoch := min v.activationEpoch epoch }
    return v
  if isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
      hasExecutionWithdrawalCredential v then
    return v
  let withdrawable ← if v.slashed then pure v.withdrawableEpoch else do
    let late ← liftAccessor (liftArith (addChecked epoch withdrawabilityDelay))
    pure (min late v.withdrawableEpoch)
  return { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch := withdrawable }

/-- PQ `compute_validators`, at spec 488ade24c: the validators after the upgrade, in registry
order. -/
def computeValidators (withdrawabilityDelay : Epoch) (pre : BeaconState preset .hegota) :
    Except TransitionError (Array Validator) := do
  let registered := pqRegisteredIndices pre
  pre.validators.data.zipIdx.mapM fun (v, i) =>
    upgradePqValidator (getCurrentEpoch pre) pre.finalizedCheckpoint.epoch withdrawabilityDelay
      (registered.contains i) v

/-- PQ `compute_upgrade_attesting_set`, at spec [0ea9ee01d] (WIP mirror of
pq-fast/gloas-min-ring 0ea9ee01d): the attesting set of an epoch at the upgrade, with the largest
candidates as the core, with no entry budget, and an orbit drawn from the others.

[0ea9ee01d]: https://github.com/ethlabs-org/consensus-specs/blob/0ea9ee01d/specs/_features/pq/fork.md#new-compute_upgrade_attesting_set
-/
def computeUpgradeAttestingSet (config : Config) (post : BeaconState preset .pq) (epoch : Epoch) :
    Except AccessorError (AttestingSet preset) := do
  let candidates ← getAttestingCandidates post (Nat.le_refl _) epoch
  let core := (← getCoreEntrants post [] candidates).take config.CORE_SIZE.toNat
  computeAttestingSet config post epoch core.mergeSort candidates

/-- Upgrade a Heze state whose consolidation entries are merged, applying the validator
assignments in registry order.

The proposers of the upgrade epoch and of the lookahead are drawn again on the upgraded state.

So each of them is registered and active, and the upgrade fails when no registered validator is
active. -/
def upgradeToPqMerged (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .pq) := do
  let validators ← computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre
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
    latestExecutionPayloadBid := fun _ =>
      { bid with blobKzgCommitments := bid.blobKzgCommitments.cast .pq }
    payloadExpectedWithdrawals := fun _ => (pre.payloadExpectedWithdrawals (by decide)).cast .pq
    ptcWindow := fun _ => .ofVector committees
    validatorPqRegistrations := fun _ => pre.validatorPqRegistrations (by decide)
    builderPqRegistrations := fun _ => pre.builderPqRegistrations (by decide)
    validatorPreregistrations := fun _ => ⟨#[]⟩
    -- The attesting sets are written below, on the upgraded state.
    attestingSets := fun _ => Vector.replicate _ default
    coreEntryBalance := fun _ => 0 }
  -- The attesting sets of the upgrade epoch and the next. Those of the two epochs before stay
  -- empty, so those epochs are left to Heze (WIP mirror of pq-fast/gloas-min-ring 0ea9ee01d).
  let epoch := getCurrentEpoch pre
  let post ← liftAccessor <| [epoch, ← liftAccessor (liftArith (addChecked epoch 1))].foldlM
    (init := post) fun post nextEpoch => do
      let attestingSet ← computeUpgradeAttestingSet config post nextEpoch
      let attestingSets ← writeCircular (n := preset.ATTESTING_SET_EPOCHS)
        (post.attestingSets (Nat.le_refl _)) nextEpoch attestingSet
      return { post with attestingSets := fun _ => attestingSets }
  -- The proposers of the upgrade epoch and of the lookahead, with the seeds of the Heze state.
  let lookahead ← liftAccessor (initializeProposerLookahead post)
  return { post with proposerLookahead := fun _ => lookahead }

/-- The departure queues of the PQ state start again, as at the Electra upgrade (spec b002504af,
fork.md :341–347 and :384–385): the earliest exit and consolidation epochs become the first
epoch an exit can take, and the balances to consume the churn limits of the PQ state. -/
def restartDepartureQueues (config : Config) (post : BeaconState preset .pq) :
    Except TransitionError (BeaconState preset .pq) := do
  -- `compute_activation_exit_epoch(epoch)`, for the epoch of the upgrade.
  let first ← liftAccessor (liftArith (computeActivationExitEpoch preset (getCurrentEpoch post)))
  let post := { post with
    exitBalanceToConsume := fun _ => 0, earliestExitEpoch := fun _ => first
    consolidationBalanceToConsume := fun _ => 0, earliestConsolidationEpoch := fun _ => first }
  -- The churn limits read the registry of the PQ state, not the queues.
  let exit ← liftAccessor (getExitChurnLimit config post)
  let consolidation ← liftAccessor (getConsolidationChurnLimit config post)
  return { post with
    exitBalanceToConsume := fun _ => exit, consolidationBalanceToConsume := fun _ => consolidation }

/-- Upgrade a Heze state at the PQ boundary: merge the consolidation entries into their targets
(spec fa80959a1, fork.md :145–206), upgrade the merged state, then restart the departure queues. -/
def upgradeToPq (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .pq) := do
  let merged ← liftAccessor (mergeConsolidationRegistrations pre)
  restartDepartureQueues config (← upgradeToPqMerged config merged)

end EthLib.Consensus
