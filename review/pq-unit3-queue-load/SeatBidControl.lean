import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits

/-!
# From PQ a top-up seat bid can overrun the consolidation epochs

Arbitrary-state control for a form of `applyPendingDepositPq_total_of_bids`.

It is the form before its `capped` premise.

One constructed PQ state `q0` at epoch 10, on the minimal preset and config.

It is not a run from genesis.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

The sorts of the active indices are rewritten to insertion sorts, which the kernel reduces.

Validator 0 is a registered reserve validator with compounding credentials.

It has an effective balance of `2^62` and a balance of 32 ETH.

Its effective balance is above its maximum of 2048 ETH, so `q0` is not capped, but below `2^63`.

Validators 1 and 2 hold seats, with 32 and 2048 ETH.

So the churn is 65 ETH, above the activation balance.

The earliest consolidation epoch is `2^64 - 100`.

`seat_bid_overflows` takes `q0` and a 1 ETH top-up of validator 0.

It shows that they meet every premise of that form, with `cap = 2048 ETH`, `k = 64` and `n = 0`.

It also shows that the deposit fails.

The seat bid is the effective balance of `2^62`, and it replaces validator 1.

Booking it on a churn of 65 ETH moves the consolidation epoch by about `7 * 10^7` epochs.

That overflows.

`seat_bid_room` runs the same deposit with validator 0 at its maximum of 2048 ETH.

That deposit does not fail.
-/

namespace EthLib.Consensus.SeatBidControl

open Base Uint64 Serialization.Ssz

/-- A registered reserve validator with compounding credentials, an effective balance of `2^62`. -/
def reserve : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 4611686018427387904, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A seated validator with 32 ETH, the smallest seat. -/
def small : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A seated validator with 2048 ETH. -/
def large : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 2048000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A 1 ETH top-up of validator 0. -/
def d : PendingDeposit :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 1000000000, Vector.replicate 96 0, 0⟩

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

/-- A closed PQ state at slot 80, epoch 10: a large reserve validator 0 and two seats. -/
def q0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[reserve, small, large] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000, 2048000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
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
  earliestConsolidationEpoch := fun _ => 18446744073709551516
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
  validatorPqRegistrations := fun _ => ⟨#[⟨0, Vector.replicate 64 0⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[⟨1, 0, FAR_FUTURE_EPOCH⟩, ⟨2, 0, FAR_FUTURE_EPOCH⟩]⟩

/-- Whether a step failed. -/
def failed : Except TransitionError (BeaconState Preset.minimal .pq) → Bool
  | .error _ => true
  | .ok _ => false

/-- The deposit of `d` on a state, with its sorts as insertion sorts, fails or not. -/
theorem failed_iff (s : BeaconState Preset.minimal .pq) :
    (∃ error, applyPendingDepositPq Config.minimal SignatureChecks.acceptAll s (by decide) d =
      .error error) ↔
      failed (applyPendingDepositPq Config.minimal SignatureChecks.acceptAll s (by decide) d) =
        true := by
  cases applyPendingDepositPq Config.minimal SignatureChecks.acceptAll s (by decide) d <;>
    simp [failed]

/-- `q0` and `d` meet the premises of the form before `capped`, and the deposit fails.

The effective balances are below `2^63`, so only `capped` fails. -/
theorem seat_bid_overflows :
    BalancesMatch q0 ∧ ParticipationMatches q0 ∧ InactivityScoresMatch q0 ∧
      q0.validators.data.size < Preset.minimal.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      balanceSum q0 + d.amount.toNat < 2 ^ 63 ∧
      effectiveBalanceSum q0 + d.amount.toNat < 2 ^ 64 ∧
      Config.minimal.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0 ∧
      (getCurrentEpoch q0).toNat + Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
        2 ^ 64 ∧
      (∃ first, computeActivationExitEpoch Preset.minimal (getCurrentEpoch q0) = .ok first ∧
        (max (q0.earliestConsolidationEpoch (by decide)) first).toNat + (0 + 1) * 64 < 2 ^ 64) ∧
      (∀ v, (getMaxEffectiveBalance Preset.minimal v).toNat ≤ 2048000000000) ∧
      2048000000000 / (Preset.minimal.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ 64 ∧
      PqDeposits.ActiveDominated (getCurrentEpoch q0) q0 q0 ∧
      2 ^ 63 + max Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum q0) /
        Config.minimal.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2 ^ 64 ∧
      (∀ v ∈ q0.validators.data, v.effectiveBalance.toNat < 2 ^ 63) ∧
      ¬ EffectiveBalancesCapped q0 ∧
      ∃ error, applyPendingDepositPq Config.minimal SignatureChecks.acceptAll q0 (by decide) d =
        .error error := by
  refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, by decide, by decide, by decide, by decide,
    by decide, ⟨_, rfl, by decide⟩, ?_, by decide, PqDeposits.ActiveDominated.refl _ _,
    by decide, ?_, ?_, (failed_iff q0).mpr ?_⟩
  · intro v
    unfold getMaxEffectiveBalance
    split <;> decide
  · decide +kernel
  · intro capped
    have := capped reserve (by simp [q0])
    revert this
    decide
  · simp only [applyPendingDepositPq, applyTopUp, replaceSmallestAttestingValidator,
      getConsolidationChurnLimit, getTotalActiveBalance, getActiveValidatorIndicesChecked,
      getReplaceableValidatorIndices, getActiveValidatorIndices, replaceAttestingValidator,
      moveToAttestingSet, computeConsolidationEpochAndUpdateChurn,
      List.mergeSort_eq_insertionSort]
    decide +kernel

#print axioms seat_bid_overflows

/-- Validator 0 at its maximum of 2048 ETH. -/
def capped : Validator := { reserve with effectiveBalance := 2048000000000 }

/-- `q0` with validator 0 capped. -/
def q1 : BeaconState Preset.minimal .pq :=
  { q0 with validators := .ofData #[capped, small, large] (fun h => absurd h (by decide)) }

/-- With the bid at its cap, the same deposit succeeds: the failure of `q0` is the uncapped bid. -/
theorem seat_bid_room :
    failed (applyPendingDepositPq Config.minimal SignatureChecks.acceptAll q1 (by decide) d) =
      false := by
  simp only [applyPendingDepositPq, applyTopUp, replaceSmallestAttestingValidator,
    getConsolidationChurnLimit, getTotalActiveBalance, getActiveValidatorIndicesChecked,
    getReplaceableValidatorIndices, getActiveValidatorIndices, replaceAttestingValidator,
    moveToAttestingSet, computeConsolidationEpochAndUpdateChurn,
    List.mergeSort_eq_insertionSort]
  decide +kernel

#print axioms seat_bid_room

end EthLib.Consensus.SeatBidControl
