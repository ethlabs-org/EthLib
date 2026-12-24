import PqRing.DirectBoundaryControl

/-!
# The config and the Heze state of the honest core quorum witness, for the direct upgrade

It ports `QuorumWitnessSetup` to the direct upgrade of spec `3c2f7efb5`.

`QuorumWitnessSetup` stays as the setup of the historical witness of pq-orbit-swarm task 465.

`cfg` is `Config.minimal` with the same two churn constants, and Izar at epoch 10.

The base has no `PQ_FORK_EPOCH`, so the slot that reaches epoch 10 upgrades Heze to Izar once.

`heze` is the old setup's state at slot 80, with eight registered validators at 32 ETH.

Its records have the 13 fields of the current `Validator`.

It drops the two preregistration fields, which the base no longer has.

Its latest block header keeps a state root that is not zero, as in the old setup.

It is a constructed state, not a run from genesis.

`QuorumWitnessStates`, `QuorumWitnessChecks` and `QuorumWitnessRun` hold states of two upgrades.

They are not ported here: their states must be printed again from a run on this setup.

The `#eval` at the end checks that the upgrade due at `heze` reaches the `.pq` state in one step.

It also checks the fork versions that `upgrade_to_izar` writes (izar/fork.md:561-566).
-/

namespace EthLib.Consensus.QuorumWitnessDirect

open Base

/-- A validator at 32 ETH, active from epoch 0 and not exiting, with compounding credentials. -/
def light (key : UInt8) : Validator where
  pubkey := ⟨Vector.replicate 48 key⟩
  withdrawalCredentials := Vector.replicate 32 2
  effectiveBalance := 32000000000
  slashed := false
  activationEligibilityEpoch := 0
  activationEpoch := 0
  exitEpoch := FAR_FUTURE_EPOCH
  withdrawableEpoch := FAR_FUTURE_EPOCH
  xmssPubkey := Validator.zeroKey
  vrfRoot := Validator.zeroKey

/-- The self-registration of validator `i`, written at slot 0, so finalized. -/
def registration (i : Nat) : ValidatorPQRegistration :=
  ⟨i.toUInt64, Vector.replicate 80 (100 + i).toUInt8, i.toUInt64, 0, 0⟩

/-- A bid with no value, to fill the bid field of the state. -/
def hezeBid : ExecutionPayloadBid Preset.minimal .hegota where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], by decide⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- The minimal config with a core churn of one increment at small stake, Izar at epoch 10. -/
def cfg : Config := { Config.minimal with
  MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := 1000000000
  CHURN_LIMIT_QUOTIENT_GLOAS := 256
  IZAR_FORK_EPOCH := 10 }

/-- The Heze state at slot 80 with eight registered validators at 32 ETH. -/
def heze : BeaconState Preset.minimal .hegota where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 7,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[light 1, light 2, light 3, light 4, light 5, light 6, light 7, light 8]
    (fun h => absurd h (by decide))
  balances := ⟨Array.replicate 8 32000000000, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun _ => .of committee
  nextSyncCommittee := fun _ => .of committee
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => hezeBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨((List.range 8).map registration).toArray⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The upgrade to Izar is due at `heze`, at the first slot of epoch 10. -/
theorem upgradeDue_heze : upgradeDue cfg ⟨.hegota, heze⟩ = true := by decide +kernel

#print axioms upgradeDue_heze

/-- Run the upgrades due at `heze`, and check the fork and the fork versions they reach. -/
def run : IO Unit := do
  let .ok after := processUpgrades cfg .bls ⟨.hegota, heze⟩
    | throw (IO.userError "the upgrades of the slot fail")
  DirectBoundaryControl.check (after.fork == .pq) "the upgrades of the slot reach the .pq state"
  let .ok post := upgradeToIzar1880 cfg heze | throw (IO.userError "the upgrade fails")
  IO.println s!"fork versions after the upgrade: {repr post.forkVersions}"
  DirectBoundaryControl.check (post.forkVersions ==
      ⟨heze.forkVersions.currentVersion, cfg.IZAR_FORK_VERSION, 10⟩)
    "the previous version is Heze's own, and the current one is IZAR_FORK_VERSION"

#eval run

end EthLib.Consensus.QuorumWitnessDirect
