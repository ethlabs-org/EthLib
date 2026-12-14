import EthLib.Consensus.Transition.EpochUpdates

/-!
# The PQ registry stage succeeds on an empty registry under any configuration

This is the control for the PQ-FORK section "Registry totality for generic configurations".

It is written for pq-orbit-swarm task 358.

It uses one constructed PQ state `s0` on the mainnet preset, at slot 0, with no validators.

The ring here is spec 0272625d3, which runs the Electra pass at PQ.

- `registry_ok`: for every configuration, the registry stage at `s0` returns `s0`.
  That includes `zeroed`, the mainnet configuration with a consolidation churn quotient of 0.
- `churn_fails`: under `zeroed` the consolidation churn of `s0` is an error, a division by 0.
  So the stage at `s0` reads no consolidation churn.
- `registry_ok_mainnet` and `registry_ok_zeroed` state both cases.
-/

namespace EthLib.Consensus.RegistryElectraControl

open Base Uint64 Serialization.Ssz

/-- The mainnet configuration with a consolidation churn quotient of 0. -/
def zeroed : Config :=
  { Config.mainnet with CONSOLIDATION_CHURN_LIMIT_QUOTIENT := 0 }

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.mainnet .pq where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 0
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A PQ state on the mainnet preset at slot 0, with no validators. -/
def s0 : BeaconState Preset.mainnet .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 0
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0,
    Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[] (fun h => absurd h (by decide))
  balances := ⟨#[], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 0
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
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun h => absurd h.2 (by decide)
  builderPqRegistrations := fun h => absurd h.2 (by decide)
  validatorPreregistrations := fun _ => ⟨#[]⟩
  builderPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0

/-- For every configuration, the registry stage at `s0` returns `s0`.

The stage computes the activation epoch 5 and visits no validator, so it reads no field of `config`.

The proof is `rfl` for a free `config`, so no case of the configuration is assumed. -/
theorem registry_ok (config : Config) : processRegistryUpdates config s0 = .ok s0 := rfl

#print axioms registry_ok

/-- `s0` is at slot 0, and has no validators. -/
theorem s0_empty : s0.slot = 0 ∧ s0.validators.data.size = 0 := ⟨rfl, rfl⟩

/-- `zeroed` has a consolidation churn quotient of 0, and the mainnet configuration does not. -/
theorem zeroed_quotient :
    zeroed.CONSOLIDATION_CHURN_LIMIT_QUOTIENT = 0 ∧
      Config.mainnet.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0 := by
  decide

/-- Under `zeroed` the consolidation churn of `s0` is an error, a division by 0.

So a registry stage that read it at `s0` would fail. -/
theorem churn_fails : ∀ churn, getConsolidationChurnLimit zeroed s0 ≠ .ok churn := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is an error.
  have h : (match getConsolidationChurnLimit zeroed s0 with
      | .ok _ => false | .error _ => true) = true := by
    decide +kernel
  intro churn ok
  rw [ok] at h
  exact Bool.false_ne_true h

#print axioms churn_fails

/-- The registry stage at `s0` returns `s0` under the mainnet configuration. -/
theorem registry_ok_mainnet : processRegistryUpdates Config.mainnet s0 = .ok s0 :=
  registry_ok Config.mainnet

/-- The registry stage at `s0` returns `s0` under `zeroed`, though its consolidation churn fails. -/
theorem registry_ok_zeroed :
    processRegistryUpdates zeroed s0 = .ok s0 ∧
      ∀ churn, getConsolidationChurnLimit zeroed s0 ≠ .ok churn :=
  ⟨registry_ok zeroed, churn_fails⟩

#print axioms registry_ok_zeroed

end EthLib.Consensus.RegistryElectraControl
