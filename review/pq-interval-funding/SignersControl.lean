import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits

/-!
# A constructed-state control: a flagged validator exiting at the epoch boundary

One closed PQ state on the minimal preset at slot 80 (epoch 10), with `PQ_FORK_EPOCH := 9`.
It is a constructed state, not a run reached from genesis. The file has no `module` header, so
the kernel reads the bodies of the definitions it evaluates.

- Validator 0 is active with no exit, holds 32 ETH and set all three flags in epoch 9.
- Validator 1 is active from epoch 0, holds 32 ETH, set all three flags in epoch 9 and exits at
  epoch 10: it is active in epoch 9 and not in epoch 10.
- Validators 2 and 3 are unscheduled reserve validators of 32 ETH that stay in the reserve.

So each flag of epoch 9 was set by 64 ETH, while the active balance of epoch 10 is 32 ETH: the
premise `signed` of `processReserveRewards_balanceSum_le_at`, the Altair conjunct of
`SignersWithinActive`, fails at this state. It is also the state at the input of the reserve stage,
since the stages before it keep the registry, the slot and the flags (`EpochTrace.rewardReads`).

The reserve rewards then pay more than `Preset.reserveIssuanceAt`, so the limit that
`epochReplayAction` records for the reserve event does not bound its credits on this state.
-/

namespace EthLib.Consensus.PqSignersControl

open Base Uint64

/-- The minimal configuration, with PQ from epoch 9. -/
def controlConfig : Config := { Config.minimal with PQ_FORK_EPOCH := 9 }

/-- An active validator of 32 ETH with no exit. -/
def activeRecord : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- Validator 1: active from epoch 0, exiting at epoch 10, withdrawable at 20. Validators 2 and 3:
unscheduled reserve validators that stay in the reserve. -/
def departing (tag : UInt8) : Validator :=
  if tag = 2 then
    ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, 10, 20⟩
  else
    ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, 32000000000, false, 5, FAR_FUTURE_EPOCH,
      FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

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

/-- The control state at slot 80. Validators 0 and 1 set all three flags in epoch 9. -/
def s2 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[activeRecord, departing 2, departing 3, departing 4]
    (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000, 32000000000, 32000000000], fun _ => by decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[7, 7, 0, 0], fun h => absurd h (by decide)⟩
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


/-- The active balance of epoch 10 is validator 0 alone, 32 ETH. -/
theorem active_s2 : getTotalActiveBalance s2 = .ok 32000000000 := by
  decide +kernel

/-- The source flag of epoch 9 was set by validators 0 and 1, 64 ETH. -/
theorem participating_s2 :
    getUnslashedParticipatingIndices s2 (by decide) 0 (getPreviousEpoch s2) = .ok [0, 1] ∧
      getTotalBalance s2 [0, 1] = .ok 64000000000 := by
  decide +kernel

/-- Constructed state: the premise `signed` of `processReserveRewards_balanceSum_le_at`, which is
the Altair conjunct of `SignersWithinActive`, fails: the signers of epoch 9 exceed the active
balance of epoch 10. -/
theorem not_signed_s2 : ¬ (∀ altair : .altair ≤ Fork.pq,
    ∀ flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length, ∀ indices participatingBalance,
      getUnslashedParticipatingIndices s2 altair flagIndex.val.toUInt64
          (getPreviousEpoch s2) = .ok indices →
      getTotalBalance s2 indices = .ok participatingBalance →
      participatingBalance ≤ 32000000000) := by
  intro signed
  have bound := signed (by decide) ⟨0, by decide⟩ [0, 1] 64000000000
    participating_s2.1 participating_s2.2
  exact absurd bound (by decide)


/-- Constructed state: the reserve rewards credit validators 2 and 3 10 038 768 Gwei each,
20 077 536 Gwei in all, more than the reserve issuance of the state, 11 154 186 Gwei, which the
replay records as the limit of the reserve event.

The curve reads 96 ETH (validator 0 and the reserve), and the reserve of epoch 9 is 64 ETH. -/
theorem reserveRewards_exceed_issuance_s2 :
    getBaseRewardTotal controlConfig s2 = .ok 96000000000 ∧
      reserveEffectiveSum controlConfig.PQ_FORK_EPOCH s2 (getPreviousEpoch s2) = 64000000000 ∧
      (processReserveRewards controlConfig s2 (Nat.le_refl _)).map (·.balances.data) =
        .ok #[32000000000, 32000000000, 32010038768, 32010038768] ∧
      Preset.minimal.reserveIssuanceAt controlConfig s2 = 11154186 ∧
      11154186 < 2 * 10038768 := by
  decide +kernel

end EthLib.Consensus.PqSignersControl

#print axioms EthLib.Consensus.PqSignersControl.not_signed_s2
#print axioms EthLib.Consensus.PqSignersControl.reserveRewards_exceed_issuance_s2
