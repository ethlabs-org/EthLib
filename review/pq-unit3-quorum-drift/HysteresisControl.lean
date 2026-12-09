module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept

/-!
# From PQ the bands of `Hysteresis` fail at a frozen reserve validator

Arbitrary-state control for the hysteresis premise of `effectiveRise_le` and of QuorumDrift.

The state is F1's `FrozenDriftControl.q0` template on the minimal preset, at epoch 10.

It is not a run from genesis.

`reserve` holds one compounding validator without an attester record, so it is in the reserve.

Its effective balance is 32 ETH and its balance 132 ETH, as after a 100 ETH top-up.

`hysteresis_up_fails` shows that the upward band of `Hysteresis` fails there.

`updateHysteresisAt_holds` shows that the band at the update cap holds, since the cap is frozen.

`exiting` holds the same validator with exit epoch 10, the current epoch, so it is not active.

`updateHysteresisAt_fails_at_exit` shows that the band at the update cap fails there.

So the PQ boundary lemmas leave out a validator whose exit epoch is the current epoch.
-/

namespace EthLib.Consensus.HysteresisControl

open Base Uint64 Serialization.Ssz

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .pq where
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
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A closed PQ state at slot 80, epoch 10.

It is a template: `reserve` and `exiting` replace its registry. -/
def base : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[] (fun h => absurd h (by decide))
  balances := ⟨#[], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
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
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[]⟩

/-- An active compounding validator with a 32 ETH effective balance and no record. -/
def frozen : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The same validator, exiting at epoch 10. -/
def leaving : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, 10, 266⟩

/-- `base` with `frozen` at position 0 and a balance of 132 ETH. -/
def reserve : BeaconState Preset.minimal .pq :=
  { base with
    validators := .ofData #[frozen] (fun h => absurd h (by decide))
    balances := ⟨#[132000000000], fun h => absurd h (by decide)⟩
    previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
    currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
    inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩ }

/-- `reserve` with the validator exiting at the current epoch. -/
def exiting : BeaconState Preset.minimal .pq :=
  { reserve with validators := .ofData #[leaving] (fun h => absurd h (by decide)) }

/-- The validator of `reserve` is in the reserve at the current epoch. -/
theorem frozen_in_reserve :
    isReserveValidator reserve (by decide) 0 (getCurrentEpoch reserve) = true := by decide

#print axioms frozen_in_reserve

/-- The upward band of `Hysteresis` fails at position 0 of `reserve`. -/
theorem hysteresis_up_fails :
    ¬ ∀ (validator : Validator) (balance : Gwei),
      reserve.validators.data[0]? = some validator →
      reserve.balances.data[0]? = some balance →
      validator.effectiveBalance < withdrawalMaxEffectiveBalance Preset.minimal .pq validator →
      balance.toNat ≤ validator.effectiveBalance.toNat + Preset.minimal.upwardBand := by
  intro up
  have := up frozen 132000000000 rfl rfl (by decide)
  revert this
  decide

#print axioms hysteresis_up_fails

/-- The band at the update cap holds at position 0 of `reserve`, since the cap is frozen. -/
theorem updateHysteresisAt_holds : UpdateHysteresisAt reserve 0 := by
  intro validator balance found read
  simp only [reserve] at found read
  cases found
  cases read
  decide

#print axioms updateHysteresisAt_holds

/-- At an exit at the current epoch the cap is the largest, and the band fails. -/
theorem updateHysteresisAt_fails_at_exit : ¬ UpdateHysteresisAt exiting 0 := by
  intro holds
  have := (holds leaving 132000000000 rfl rfl).1
  revert this
  decide

#print axioms updateHysteresisAt_fails_at_exit

end EthLib.Consensus.HysteresisControl
