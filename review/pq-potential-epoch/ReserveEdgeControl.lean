module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits

/-!
# A constructed-state control for the reserve rewards at PQ

One closed PQ state `s0` on the minimal preset, at slot 80 (epoch 10), with `PQ_FORK_EPOCH := 9`.
It is a constructed state, not a run reached from genesis.

Validator 0 is active, holds 32 ETH and set all three flags in epoch 9.
Validators 1 to 3 are unscheduled reserve validators of 32 ETH each, with a full reserve exit at
epoch 10: exit and withdrawal 10. They are in the reserve at epoch 9 and leave it at epoch 10.

So the curve reads only validator 0, 32 ETH, while the reserve rewards pay all three.
The control evaluates `processReserveRewards` in the kernel and reads:

- each departing validator is credited 8 693 836 Gwei, 26 081 508 Gwei in all;
- the supply potential at epoch 11 rises by exactly that sum, so the reserve stage raises it;
- that sum exceeds the epoch issuance bound before Altair at the budget of all effective balances,
  128 ETH, which is 22 897 408 Gwei;
- the reserve issuance bound, 28 980 451 Gwei, covers it.
-/

namespace EthLib.Consensus.PqReserveEdgeControl

open Base

/-- The minimal configuration, with PQ from epoch 9. -/
def controlConfig : Config := { Config.minimal with PQ_FORK_EPOCH := 9 }

/-- An active validator of 32 ETH with no exit. -/
def activeRecord : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- An unscheduled reserve validator of 32 ETH with a full reserve exit at epoch 10. -/
def departingRecord (tag : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, 32000000000, false, 5, FAR_FUTURE_EPOCH, 10,
    10⟩

/-- A bid with no value, for the payload fields of the state. -/
def emptyBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 0
  parentBlockRoot := Vector.replicate 32 0
  blockHash := Vector.replicate 32 0
  prevRandao := Vector.replicate 32 0
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The control state at slot 80, with the given balances. -/
def controlState (balances : Array Gwei) (sized : balances.size = 4) :
    BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨79, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[activeRecord, departingRecord 2, departingRecord 3, departingRecord 4]
    (fun h => absurd h (by decide))
  balances := ⟨balances, fun _ => by rw [sized]; decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[7, 0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0, 0], fun h => absurd h (by decide)⟩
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
  latestExecutionPayloadBid := fun _ => emptyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩

/-- The state before the reserve rewards: every balance is 32 ETH. -/
def s0 : BeaconState Preset.minimal .pq :=
  controlState #[32000000000, 32000000000, 32000000000, 32000000000] rfl

/-- The state after them: each departing validator gains 8 693 836 Gwei. -/
def t0 : BeaconState Preset.minimal .pq :=
  controlState #[32000000000, 32008693836, 32008693836, 32008693836] rfl

/-- Constructed state: the reserve rewards succeed and credit the three departing validators. -/
theorem reserveRewards_s0 : processReserveRewards controlConfig s0 (Nat.le_refl _) = .ok t0 := by
  decide +kernel

/-- Constructed state: the reserve stage raises the supply potential at epoch 11 by its credits,
26 081 508 Gwei. The slashed balances are zero, so the rest of the potential rises by as much. -/
theorem supplyPotential_t0 :
    supplyPotential t0 11 = supplyPotential s0 11 + 26081508 ∧
      slashedBalanceSum t0 = 0 ∧ slashedBalanceSum s0 = 0 := by
  decide +kernel

/-- Constructed state: the credits exceed the issuance bound before Altair at the budget of all
effective balances, and the reserve issuance covers them.

The reserve of epoch 9 holds 96 ETH, and the curve reads 32 ETH, at 357 771 Gwei per increment. -/
theorem credits_exceed_issuance :
    effectiveBalanceSum s0 = 128000000000 ∧
      Preset.minimal.epochIssuanceBeforeAltair (effectiveBalanceSum s0) = 22897408 ∧
      22897408 < 26081508 ∧
      reserveEffectiveSum controlConfig.PQ_FORK_EPOCH s0 (getPreviousEpoch s0) = 96000000000 ∧
      getBaseRewardTotal controlConfig s0 = .ok 32000000000 ∧
      getBaseRewardPerIncrement Preset.minimal 32000000000 = .ok 357771 ∧
      Preset.minimal.reserveIssuance 96000000000 357771 = 28980451 ∧
      26081508 ≤ 28980451 := by
  decide +kernel

end EthLib.Consensus.PqReserveEdgeControl
