import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Transition.UpgradePq

/-!
# From e81f60632 a PQ switch raises a capped balance without moving any balance

Arbitrary-state control for path (ii) of `switchToCompoundingValidator_cases` (r459).

From PQ a switch of a compounding validator writes `MAX_EFFECTIVE_BALANCE_PQ` to its cap bytes.

It changes only bytes 1 and 2 of the credentials, and queues no excess.

So `min balance cap` can rise in the step, while the balance stays.

`switchToCompoundingValidator_lookup` (Apriori/Reserved/Operations) says it never rises.

`state` is a constructed minimal PQ state at slot 80, epoch 10; it is not a run from genesis.

Validator 0 is compounding with bytes 1 and 2 zero, so its cap is 2048 ETH.

It has effective balance 2048 ETH and balance 2100 ETH.

Validator 1 is the `fallen` validator of the upgrade-band control, storing 100 ETH.

Both hold seats.

- `valid_request`: a switch request of 0 from its own address is valid at PQ.
- `capped_before`: before the switch, `min balance cap` of 0 is 2048 ETH.
- `switch_raises`: after the switch its balance is 2100 ETH, its cap 8192 ETH, and the minimum 2100.
-/

namespace EthLib.Consensus.SwitchRaiseControl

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

/-- A compounding validator with bytes 1 and 2 zero: its cap is 2048 ETH. -/
def plain : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, storing 0 0, 2048000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A compounding validator storing 100 ETH, at effective balance 1800 ETH. -/
def fallen : Validator :=
  ⟨⟨Vector.replicate 48 2⟩, storing 100 0, 1800000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- A registration with empty PQ data. -/
def register (index : ValidatorIndex) : ValidatorPQRegistration :=
  ⟨index, Vector.replicate 64 0⟩

/-- A closed PQ state at slot 80, epoch 10, with the registry, balances and records given. -/
def postWith (validators : Array Validator) (balances : Array Gwei)
    (records : Array AttesterRecord) (paid : balances.size = 2) :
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
  validatorPqRegistrations := fun _ => ⟨#[register 0, register 1]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨records⟩

/-- Both validators hold seats. -/
def records : Array AttesterRecord :=
  #[⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩, ⟨1, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩]

/-- The PQ state before the switch. -/
def state : BeaconState Preset.minimal .pq :=
  postWith #[plain, fallen] #[2100000000000, 1801000000000] records rfl

/-- A switch request of 0, from the address of its credentials. -/
def request : ConsolidationRequest :=
  ⟨credentialAddress plain.withdrawalCredentials, plain.pubkey, plain.pubkey⟩

/-- The request is a valid switch at PQ: 0 is compounding with a cap below 8192 ETH. -/
theorem valid_request : isValidSwitchToCompoundingRequest state request plain = true := by
  decide +kernel

#print axioms valid_request

/-- Before the switch, `min balance cap` of 0 is 2048 ETH. -/
theorem capped_before :
    min (state.balances.data[0]!).toNat
      (withdrawalMaxEffectiveBalance Preset.minimal .pq plain).toNat = 2048000000000 := by
  decide +kernel

#print axioms capped_before

/-- After the switch 0 keeps its balance, its cap is 8192 ETH and `min balance cap` is 2100 ETH. -/
theorem switch_raises :
    (match switchToCompoundingValidator state (by decide) 0 with
      | .ok after => after.balances.data == state.balances.data &&
          (after.validators.data[0]?.map fun w =>
            (withdrawalMaxEffectiveBalance Preset.minimal .pq w,
              min (after.balances.data[0]!).toNat
                (withdrawalMaxEffectiveBalance Preset.minimal .pq w).toNat)) ==
            some (8192000000000, 2100000000000)
      | .error _ => false) = true := by
  decide +kernel

#print axioms switch_raises

end EthLib.Consensus.SwitchRaiseControl
