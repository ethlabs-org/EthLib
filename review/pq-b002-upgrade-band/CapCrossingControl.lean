import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Transition.UpgradePq

/-!
# A stored cap above 2048 ETH breaks the band right after the PQ upgrade

Arbitrary-state control for the band exception of the PQ upgrade (r443, r450).

Heze ignores bytes 1 and 2 of compounding credentials, so its cap is 2048 ETH.

From PQ, `withdrawalMaxEffectiveBalance` reads them as a stored cap in `[32, 8192]` ETH.

The Heze state `pre` is at slot 80, epoch 10, with epoch 10 finalized, on the minimal preset.

It is not a run from genesis.

Both validators are registered, active and compounding.

- 0 stores 8192 ETH, with effective balance 2048 ETH and balance 2100 ETH.
- 1 stores 100 ETH, with effective balance 1800 ETH and balance 1801 ETH.

From PQ a stored cap below 2048 ETH reads as 2048 ETH, so validator 1's cap stays 2048 ETH.

`post` is a PQ state with the registry, balances and slot of the upgrade, and empty attesting sets.

These are the only fields that `Hysteresis` and `UpdateHysteresisAt` read.

- `pre_bands`: the bands of `Hysteresis` hold at Heze: 0 is at its cap, and 1 is within the band.
- `upgrade_keeps`: a registered validator keeps its epochs and takes the keys of its PQ data.
- `caps_at_pq`: from PQ the cap of 0 is 8192 ETH and that of 1 is 2048 ETH.
- `raised_band_fails` and `raised_hysteresis_fails`: at 0 the band after the upgrade fails.
- `fallen_band_holds`: at 1 it holds, since its balance is within the band.
-/

namespace EthLib.Consensus.CapCrossingControl

open Base Uint64 Serialization.Ssz

/-- A bid with no value, at Heze. -/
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

/-- A bid with no value, at PQ. -/
def pqBid : ExecutionPayloadBid Preset.minimal .pq :=
  { hezeBid with blobKzgCommitments := ⟨#[], by decide⟩ }

/-- Compounding credentials whose bytes 1 and 2 store `low + 256 * high` ETH. -/
def storing (low high : UInt8) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 1 then low else if i.val = 2 then high else 2

/-- A compounding validator storing 8192 ETH, at effective balance 2048 ETH. -/
def raised : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, storing 0 32, 2048000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Vector.replicate 36 0, Vector.replicate 36 0⟩

/-- A compounding validator storing 100 ETH, at effective balance 1800 ETH. -/
def fallen : Validator :=
  ⟨⟨Vector.replicate 48 2⟩, storing 100 0, 1800000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Vector.replicate 36 0, Vector.replicate 36 0⟩

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- PQ data of 72 equal bytes. -/
def pqData (byte : UInt8) : Vector UInt8 72 := Vector.replicate 72 byte

/-- A registration at slot 0 with the PQ data of one byte. -/
def register (index : ValidatorIndex) (byte : UInt8) : ValidatorPQRegistration :=
  ⟨index, pqData byte, 0⟩

/-- Validator 0 after the upgrade, with the keys of its PQ data. -/
def raisedPq : Validator := upgradePqKeys (some (pqData 0)) raised

/-- Validator 1 after the upgrade, with the keys of its PQ data. -/
def fallenPq : Validator := upgradePqKeys (some (pqData 1)) fallen

/-- The Heze state before the upgrade, with `balance` at position `changed`. -/
def preWith (changed : Nat) (balance : Gwei) : BeaconState Preset.minimal .hegota where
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
  validators := .ofData #[raised, fallen]
    (fun h => absurd h (by decide))
  balances := ⟨(#[2100000000000, 1801000000000] : Array Gwei).set! changed balance,
    fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], by decide⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], by decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], by decide⟩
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
  pendingDeposits := fun _ => ⟨#[], by decide⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by decide⟩
  pendingConsolidations := fun _ => ⟨#[], by decide⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => hezeBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[register 0 0, register 1 1]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The Heze state before the upgrade. -/
def pre : BeaconState Preset.minimal .hegota := preWith 0 2100000000000

/-- A registered validator keeps its epochs at the upgrade and takes the keys of its PQ data.

`computeValidators` looks the data up in a tree map, which the kernel does not reduce.

So the check takes the lookup's result, the data that `register` writes. -/
theorem upgrade_keeps :
    (upgradePqKeys (some (pqData 0)) <$> upgradePqValidator 10 (2 ^ 14) true raised) =
        .ok raisedPq ∧
      (upgradePqKeys (some (pqData 1)) <$> upgradePqValidator 10 (2 ^ 14) true fallen) =
        .ok fallenPq := by
  decide +kernel

#print axioms upgrade_keeps

/-- The bands of `Hysteresis` hold on `pre` at every position. -/
theorem pre_bands : Hysteresis pre := by
  constructor
  all_goals
    intro position validator balance found read
    rcases position with _ | _ | position
    all_goals simp [pre, preWith] at found read
    all_goals subst found read
    all_goals decide

#print axioms pre_bands

/-- A closed PQ state at slot 80, epoch 10, with the registry and balances given. -/
def postWith (validators : Array Validator) (balances : Array Gwei) (paid : balances.size = 2) :
    BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 10⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData validators (fun h => absurd h (by decide))
  balances := ⟨balances, by rw [paid]; decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], by decide⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], by decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], by decide⟩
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
  pendingDeposits := fun _ => ⟨#[], by decide⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by decide⟩
  pendingConsolidations := fun _ => ⟨#[], by decide⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => pqBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[register 0 0, register 1 1]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  builderPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0

/-- The PQ state after the upgrade. -/
def post : BeaconState Preset.minimal .pq :=
  postWith #[raisedPq, fallenPq] pre.balances.data rfl

/-- From PQ the caps read the stored bytes: 8192 ETH for 0, and 2048 ETH for 1's 100 ETH. -/
theorem caps_at_pq :
    withdrawalMaxEffectiveBalance Preset.minimal .pq raisedPq = 8192000000000 ∧
      withdrawalMaxEffectiveBalance Preset.minimal .pq fallenPq = 2048000000000 ∧
      withdrawalMaxEffectiveBalance Preset.minimal .hegota raised = 2048000000000 := by
  decide +kernel

#print axioms caps_at_pq

/-- At 0 the band at the update cap fails after the upgrade. -/
theorem raised_band_fails : ¬ UpdateHysteresisAt post 0 := by
  intro holds
  have := (holds raisedPq 2100000000000 rfl rfl).1
  revert this
  decide +kernel

#print axioms raised_band_fails

/-- At 0 the up arm of `Hysteresis` fails after the upgrade. -/
theorem raised_hysteresis_fails : ¬ Hysteresis post := by
  intro holds
  have := holds.up 0 raisedPq 2100000000000 rfl rfl (by decide +kernel)
  revert this
  decide

#print axioms raised_hysteresis_fails

/-- At 1 the band at the update cap holds after the upgrade: 1800 ETH is above its cap. -/
theorem fallen_band_holds : UpdateHysteresisAt post 1 := by
  intro validator balance found read
  simp [post, postWith, pre, preWith] at found read
  subst found read
  decide +kernel

#print axioms fallen_band_holds

end EthLib.Consensus.CapCrossingControl
