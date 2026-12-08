import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits

/-!
# Controls: the stake that has not exited can rise without inflow

Constructed minimal-preset PQ states at slot 80, epoch 10, with `PQ_FORK_EPOCH := 9`.
They are constructed states, not runs reached from genesis. The file has no `module` header, so
the kernel reads the bodies it evaluates.

`unexitedStake s 10` is the effective balance of the validators whose exit epoch is after 10.
In both controls the sum of the balances and the queue of pending deposits do not rise, so no
deposit and no issuance pays for the rise of that stake.

(a) A consolidation re-adds exited stake. Validator 1 exited at epoch 9 and is withdrawable at 10;
its pending consolidation into the active compounding validator 2 moves its 32 ETH there. After the
update of the effective balances, the unexited stake rises from 96 ETH to 128 ETH.

(b) Hysteresis. Validator 2 holds 33.25 ETH against an effective balance of 32 ETH, at the edge of
the upward band. One Gwei credited moves its effective balance to 33 ETH: the unexited stake rises
by one ETH for a reward of one Gwei.
-/

namespace EthLib.Consensus.PqUnexitedRiseControls

open Base

def controlConfig : Config := { Config.minimal with PQ_FORK_EPOCH := 9 }

/-- A compounding validator, unslashed, active from epoch 0, with an exit and a withdrawal. -/
def record (tag : UInt8) (effective : Gwei) (exit withdrawable : Epoch) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, effective, false, 0, 0, exit, withdrawable⟩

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

/-- A state at slot 80 with four validators, their balances and the pending consolidations. -/
def controlState (validators : Array Validator) (vsized : validators.size = 4)
    (balances : Array Gwei) (sized : balances.size = 4)
    (consolidations : Array PendingConsolidation) (csized : consolidations.size ≤ 1) :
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
  validators := .ofData validators (fun _ => by rw [vsized]; decide)
  balances := ⟨balances, fun _ => by rw [sized]; decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0, 0], fun h => absurd h (by decide)⟩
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
  pendingConsolidations := fun _ => ⟨consolidations, fun _ =>
    Nat.le_trans csized (by decide)⟩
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

/-! ## (a) A consolidation re-adds exited stake -/

/-- Validator 1 exited at 9, withdrawable at 10, and consolidates into the active validator 2. -/
def consolidating : BeaconState Preset.minimal .pq :=
  controlState
    #[record 1 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH, record 2 32000000000 9 10,
      record 3 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 4 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH] rfl
    #[32000000000, 32000000000, 32000000000, 32000000000] rfl #[⟨1, 2⟩] (by decide)

/-- Constructed state: the consolidations, then the update of the effective balances, raise the
unexited stake at epoch 10 from 96 to 128 ETH. The balances stay at 128 ETH and no deposit is
pending, so neither deposits nor issuance pay for the rise. -/
theorem consolidation_reAdds :
    unexitedStake consolidating 10 = 96000000000 ∧
      balanceSum consolidating = 128000000000 ∧
      (do
        let t ← processPendingConsolidations consolidating (by decide)
        processEffectiveBalanceUpdates t).map
          (fun u => (unexitedStake u 10, balanceSum u, pendingDepositSum u)) =
        .ok (128000000000, 128000000000, 0) := by
  decide +kernel

/-! ## (b) Hysteresis -/

/-- Validator 2 holds 33.25 ETH against an effective balance of 32 ETH. -/
def banded (extra : Gwei) : BeaconState Preset.minimal .pq :=
  controlState
    #[record 1 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 2 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 3 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 4 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH] rfl
    #[32000000000, 33250000000 + extra, 32000000000, 32000000000] rfl #[] (by decide)

/-- Constructed states: without a credit the update keeps the unexited stake at 128 ETH. With a
credit of one Gwei it rises to 129 ETH: one ETH of stake for one Gwei of reward. -/
theorem hysteresis_step :
    (processEffectiveBalanceUpdates (banded 0)).map (unexitedStake · 10) = .ok 128000000000 ∧
      balanceSum (banded 1) = balanceSum (banded 0) + 1 ∧
      (processEffectiveBalanceUpdates (banded 1)).map (unexitedStake · 10) =
        .ok 129000000000 := by
  decide +kernel

/-! ## (c) A frozen cap that thaws: one band per start validator is not enough

Validator 2 was an unscheduled reserve validator, so its cap was frozen at 32 ETH while top-ups
raised its balance to 64 ETH. Refill has now scheduled it, at activation epoch 12, which thaws the
cap. The next update raises its effective balance by 32 ETH, with no credit in that epoch: far more
than an upward band of 1.25 ETH. If this state starts a run, the start allowance must cover the gap
between balance and effective balance, not one band. -/

/-- Validator 2 is scheduled at 12, with a balance of 64 ETH and an effective balance of 32 ETH. -/
def thawed : BeaconState Preset.minimal .pq :=
  controlState
    #[record 1 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      ⟨⟨Vector.replicate 48 2⟩, Vector.replicate 32 2, 32000000000, false, 9, 12, FAR_FUTURE_EPOCH,
        FAR_FUTURE_EPOCH⟩,
      record 3 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 4 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH] rfl
    #[32000000000, 64000000000, 32000000000, 32000000000] rfl #[] (by decide)

/-- Constructed state: the update alone raises the unexited stake from 128 to 160 ETH, and keeps
the balances. -/
theorem thaw_step :
    unexitedStake thawed 10 = 128000000000 ∧
      (processEffectiveBalanceUpdates thawed).map (fun u => (unexitedStake u 10, balanceSum u)) =
        .ok (160000000000, balanceSum thawed) := by
  decide +kernel

/-! ## (d) Oscillation: the effective balance rises faster than the rewards

A penalty takes validator 2 from 33.25 to 32.74 ETH, below 33 ETH less the downward band of
0.25 ETH, and its effective balance falls to 32 ETH. A reward of 0.52 ETH takes it to 33.26 ETH,
above 32 ETH plus the upward band, and its effective balance rises to 33 ETH. Each such cycle adds
1 ETH to the rises of the unexited stake for 0.52 ETH of reward, so a factor of one on the inflow is
not enough. -/

/-- Validator 2 at a balance with the effective balance given. -/
def cycled (effective balance : Gwei) : BeaconState Preset.minimal .pq :=
  controlState
    #[record 1 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 2 effective FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 3 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH,
      record 4 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH] rfl
    #[32000000000, balance, 32000000000, 32000000000] rfl #[] (by decide)

/-- Constructed states: the fall to 32 ETH after the penalty, then the rise to 33 ETH after a reward
of 0.52 ETH. -/
theorem oscillation_cycle :
    (processEffectiveBalanceUpdates (cycled 33000000000 32740000000)).map
        (fun u => (u.validators.data.map (·.effectiveBalance)).toList) =
      .ok [32000000000, 32000000000, 32000000000, 32000000000] ∧
      (processEffectiveBalanceUpdates (cycled 32000000000 33260000000)).map
        (fun u => (u.validators.data.map (·.effectiveBalance)).toList) =
      .ok [32000000000, 33000000000, 32000000000, 32000000000] ∧
      33260000000 - 32740000000 = 520000000 := by
  decide +kernel

/-! ## (e) A cycle near the ratio

After a fall from 35 ETH at a balance of 33.999999999 ETH, the effective balance is 33 ETH, a
rounding gap of almost one increment. A gain of 0.250000002 ETH passes the upward band of 1.25 ETH
and raises the effective balance to 34 ETH: a ratio of 3.99999997, against the supremum
`QUOTIENT / (UPWARD - QUOTIENT)` = 4 of single-increment rises and the factor
`UPWARD / (UPWARD - QUOTIENT)` = 5 of the allowance. -/

/-- Constructed states: the fall to 33 ETH, then the rise to 34 ETH after a gain of 0.250000002 ETH,
a ratio above 3.9999999. -/
theorem near_ratio_cycle :
    (processEffectiveBalanceUpdates (cycled 35000000000 33999999999)).map
        (fun u => (u.validators.data.map (·.effectiveBalance)).toList) =
      .ok [32000000000, 33000000000, 32000000000, 32000000000] ∧
      (processEffectiveBalanceUpdates (cycled 33000000000 34250000001)).map
        (fun u => (u.validators.data.map (·.effectiveBalance)).toList) =
      .ok [32000000000, 34000000000, 32000000000, 32000000000] ∧
      34250000001 - 33999999999 = 250000002 ∧
      1000000000 * 10000000 > 250000002 * 39999999 := by
  decide +kernel

/-! ## Mainnet figures for the amortised allowance at 2^57

Amounts in Gwei. The amortised form charges once the gap of each start validator and, per epoch,
consolidation churn 2 199 ETH, deposit churn 256 ETH, issuance 20.5 ETH and one band for each of
256 / 32 = 8 entrants, 10 ETH. The wave charge reads each at the largest rate.

- Per epoch the allowance is 2 485.5 ETH, and its wave charge over 82 181.25 epochs is 348 812 ETH.
- With the factor 5 that oscillation needs on the balance inflow, it is 12 387.5 ETH per epoch and
  1 738 444 ETH a year.
- Once: one band for each of the 4 503 599 validators of 32 ETH is 5 629 498.75 ETH, wave 9 613 ETH;
  a start gap bounded by the budget, 2^57, is wave 246 101 ETH. -/
theorem mainnet_amortised :
    Preset.mainnet.reserveIssuance (2485499753456 * 8218125 / 100) 2023907 = 348811507496305 ∧
      Preset.mainnet.reserveIssuance (12387498767280 * 8218125 / 100) 2023907 =
        1738443999363438 ∧
      Preset.mainnet.reserveIssuance (2 ^ 57 / 32000000000 * 1250000000) 2023907 =
        9613333469828 ∧
      Preset.mainnet.reserveIssuance (2 ^ 57) 2023907 = 246101403768341 := by
  decide +kernel

end EthLib.Consensus.PqUnexitedRiseControls
