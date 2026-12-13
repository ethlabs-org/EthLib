import EthLib.Consensus.Proofs.Transition.EffectiveKept

/-!
# The band at the update cap holds right after the PQ upgrade

Arbitrary-state control for the slot that crosses into PQ, `middle.fork < .pq ≤ last.fork`.

The Heze state `pre` is at slot 80, epoch 10, with epoch 10 finalized, on the minimal preset.

It is not a run from genesis.

Its registry covers the registry changes relevant to the two update caps.

It also covers the cut of `computeAttesterRecords`.
- 0: registered, active, compounding; it gets the only record, so it holds a seat.
- 1: registered, eligible at epoch 5 and not yet active; the upgrade activates it at epoch 10.
  It gets no attester record because it was not active before the upgrade, so its cap is frozen.

  It is registered and active, so it can still be drawn as a proposer.
- 2: unregistered, active, compounding and not exiting; it stays active, in the reserve.
- 3: unregistered with BLS credentials; the upgrade exits it at epoch 10, the current epoch.
- 4: registered, active, compounding; the cap of one record leaves it without a seat.

`computeValidators_pre` and `computeAttesterRecords_pre` evaluate the two computations.
`post` is a PQ state with their results, the balances of `pre` and its slot.

These are the only fields that `UpdateHysteresisAt` reads.

The proposer lookahead, which `upgradeToPq` draws last, is not evaluated.

- `pre_bands` checks the bands of `Hysteresis` on `pre` at every position.
- `post_frozen`: after the upgrade the caps of 1, 2 and 4 are frozen, and the cap of 0 is 2048 ETH.
- `post_exit_now`: position 3 exits at the current epoch, which the PQ slot lemmas leave out.
- `post_band` shows the band at the update cap at every position of `post`.
- `frozen_slack` shows the frozen cap makes the upward arm vacuous.

  With 132 ETH at position 1 the band at the update cap still holds after the upgrade.

- `unbanded_fails` shows that the bands before the upgrade are needed.

  Put 40 ETH at the exited position 3, outside the upward band of Heze.

  Then the band after the upgrade fails.
-/

namespace EthLib.Consensus.UpgradeBandControl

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
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A bid with no value, at PQ. -/
def pqBid : ExecutionPayloadBid Preset.minimal .pq :=
  { hezeBid with blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩ }

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- A compounding validator with 32 ETH, active from genesis. -/
def seated : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A compounding validator with 32 ETH, eligible at epoch 5 and not yet active. -/
def entrant : Validator :=
  ⟨⟨Vector.replicate 48 2⟩, Vector.replicate 32 2, 32000000000, false, 5, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A compounding validator with 32 ETH, active and not exiting. -/
def reserve : Validator :=
  ⟨⟨Vector.replicate 48 3⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A validator with BLS credentials and 31 ETH, active and not exiting. -/
def legacy : Validator :=
  ⟨⟨Vector.replicate 48 4⟩, Vector.replicate 32 0, 31000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A second compounding validator with 32 ETH, active from genesis. -/
def unseated : Validator :=
  ⟨⟨Vector.replicate 48 5⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A registration with empty PQ data. -/
def register (index : ValidatorIndex) : ValidatorPQRegistration :=
  ⟨index, Vector.replicate 64 0⟩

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
  validators := .ofData #[seated, entrant, reserve, legacy, unseated]
    (fun h => absurd h (by decide))
  balances := ⟨(#[33000000000, 33000000000, 33000000000, 32000000000, 33000000000] :
    Array Gwei).set! changed balance, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0, 0, 0], fun h => absurd h (by decide)⟩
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
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[register 0, register 1, register 4]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- The Heze state before the upgrade. -/
def pre : BeaconState Preset.minimal .hegota := preWith 0 33000000000

/-- The registry after the upgrade: the entrant is active and the BLS validator exits now. -/
def upgraded : Array Validator :=
  #[seated, { entrant with activationEpoch := 10 }, reserve,
    { legacy with exitEpoch := 10, withdrawableEpoch := 10 + 2 ^ 14 }, unseated]

/-- The upgrade rewrites the epochs as `upgraded` says. -/
theorem computeValidators_pre : computeValidators (2 ^ 14) pre = .ok upgraded := by
  decide +kernel

#print axioms computeValidators_pre

/-- With one place, only validator 0 gets a record. -/
theorem computeAttesterRecords_pre :
    computeAttesterRecords 1 pre = .ok #[⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩] := by
  -- The kernel does not reduce `mergeSort`; the candidates are already in order.
  simp only [computeAttesterRecords, pqSignerIndices]
  rw [List.mergeSort_of_pairwise]
  all_goals decide +kernel

#print axioms computeAttesterRecords_pre

/-- The bands of `Hysteresis` hold on `pre` at every position. -/
theorem pre_bands : Hysteresis pre := by
  constructor
  all_goals
    intro position validator balance found read
    rcases position with _ | _ | _ | _ | _ | position
    all_goals simp [pre, preWith] at found read
    all_goals subst found read
    all_goals decide

#print axioms pre_bands

/-- A closed PQ state at slot 80, epoch 10, with the registry, balances and records given. -/
def postWith (validators : Array Validator) (balances : Array Gwei)
    (records : Array AttesterRecord) (paid : balances.size = 5) :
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
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0, 0, 0], fun h => absurd h (by decide)⟩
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
  latestExecutionPayloadBid := fun _ => pqBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[register 0, register 1, register 4]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨records⟩

/-- The records of the upgrade. -/
def records : Array AttesterRecord := #[⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩]

/-- The PQ state after the upgrade: its registry, balances and records are those of the upgrade. -/
def post : BeaconState Preset.minimal .pq :=
  postWith upgraded (pre.balances.data) records rfl

/-- Validator 3 exits at the current epoch, which the PQ slot lemmas leave out. -/
theorem post_exit_now :
    (post.validators.data[3]?.map (·.exitEpoch)) = some (getCurrentEpoch post) := by
  decide

#print axioms post_exit_now

/-- Validators 1, 2 and 4 are active without a seat after the upgrade: their caps are frozen. -/
theorem post_frozen :
    [1, 2, 4].all (fun i => post.validators.data[i]?.any fun v =>
      effectiveBalanceCapOf post (by decide) i.toUInt64 v == v.effectiveBalance) = true ∧
    (post.validators.data[0]?.any fun v =>
      effectiveBalanceCapOf post (by decide) 0 v == 2048000000000) = true := by
  decide +kernel

#print axioms post_frozen

/-- The band at the update cap holds at every position of `post`. -/
theorem post_band : ∀ i, UpdateHysteresisAt post i := by
  intro position validator balance found read
  rcases position with _ | _ | _ | _ | _ | position
  all_goals simp [post, postWith, upgraded, pre, preWith] at found read
  all_goals subst found read
  all_goals decide +kernel

#print axioms post_band

/-- Put 132 ETH at the entrant, outside the Heze band.

Then the band after the upgrade still holds there, since its cap is frozen. -/
theorem frozen_slack :
    UpdateHysteresisAt (postWith upgraded (preWith 1 132000000000).balances.data records rfl)
      1 := by
  intro validator balance found read
  simp [postWith, upgraded, preWith] at found read
  subst found read
  decide +kernel

#print axioms frozen_slack

/-- Put 40 ETH at the exited BLS validator, outside the Heze band.

Then the band after the upgrade fails there.

Its cap is the largest, 32 ETH, so the Heze band is needed. -/
theorem unbanded_fails :
    ¬ UpdateHysteresisAt (postWith upgraded (preWith 3 40000000000).balances.data records rfl)
      3 := by
  intro holds
  have := (holds { legacy with exitEpoch := 10, withdrawableEpoch := 10 + 2 ^ 14 } 40000000000
    rfl rfl).1
  revert this
  decide +kernel

#print axioms unbanded_fails

end EthLib.Consensus.UpgradeBandControl
